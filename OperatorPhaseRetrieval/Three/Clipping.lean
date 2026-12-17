import Mathlib.Tactic.Linarith
import OperatorPhaseRetrieval.Three.Angular
import OperatorPhaseRetrieval.Three.Histories

/-! A uniform square-tail estimate via the moment generating function. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory

def clip (L x : ℝ) : ℝ := max (-L) (min L x)

theorem clip_measurable (L : ℝ) : Measurable (clip L) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem clip_bound {L : ℝ} (h : 0 ≤ L) (x : ℝ) : |clip L x| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_neg {L : ℝ} (h : 0 ≤ L) (x : ℝ) : clip L (-x) = -clip L x := by
  unfold clip
  simp only [← max_neg_neg, ← min_neg_neg, neg_neg]
  grind

theorem clip_zero_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) μ) {L : ℝ} (h : 0 ≤ L) :
    ∫ ω, clip L (X ω) ∂μ = 0 := by
  have hn := gaussianReal_neg hX
  rw [neg_zero] at hn
  have he := (hX.integral_comp (clip_measurable L).aestronglyMeasurable).trans
    (hn.integral_comp (clip_measurable L).aestronglyMeasurable).symm
  simp only [Function.comp_def,Pi.neg_apply,clip_neg h,integral_neg] at he
  linarith

theorem tail_point {t : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    (x - clip (4*t) x)^2 ≤ 16 * Real.exp (-(6*t^2)) *
      (Real.exp ((2*t)*x) + Real.exp ((-(2*t))*x)) := by
  by_cases hx : |x| ≤ 4*t
  · rw [clip,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  push Not at hx
  have h₁ : (x - clip (4*t) x)^2 ≤ |x|^2 := by
    rw [sq_abs]
    unfold clip
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h] at hx
      rw [min_eq_right (by linarith : x ≤ 4*t),max_eq_left (by linarith : x ≤ -(4*t))]
      nlinarith
    · rw [abs_of_nonneg h] at hx
      rw [min_eq_left hx.le,max_eq_right (by linarith : -(4*t) ≤ 4*t)]
      nlinarith
  have h₂ : |x| ≤ 4 * Real.exp (|x|/4) := by linarith [Real.add_one_le_exp (|x|/4)]
  have h₃ : |x|/4 + |x|/4 ≤ -(6*t^2) + 2*t*|x| := by
    nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg x),
      mul_le_mul_of_nonneg_left hx.le (show 0 ≤ t by linarith)]
  calc
    _ ≤ (4 * Real.exp (|x|/4))^2 := h₁.trans (pow_le_pow_left₀ (abs_nonneg _) h₂ 2)
    _ = 16 * Real.exp (|x|/4 + |x|/4) := by rw [Real.exp_add]; ring
    _ ≤ 16 * Real.exp (-(6*t^2) + 2*t*|x|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by norm_num)
    _ ≤ _ := by
      rw [Real.exp_add,← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [abs_of_nonpos h,mul_neg,neg_mul]
        exact le_add_of_nonneg_left (by positivity)

theorem gaussian_tail {t : ℝ} (ht : 1 ≤ t) :
    (∫ x, (x - clip (4*t) x)^2 ∂gaussianReal 0 1) ≤ 32 * Real.exp (-(4*t^2)) := by
  have hi (c : ℝ) : Integrable (fun x => Real.exp (c*x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have he (c : ℝ) : (∫ x, Real.exp (c*x) ∂gaussianReal 0 1) = Real.exp (c^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c
  have hm := ((hi (2*t)).add (hi (-(2*t)))).const_mul (16 * Real.exp (-(6*t^2)))
  have hb : Integrable (fun x => (x - clip (4*t) x)^2) (gaussianReal 0 1) := by
    apply hm.mono' (((measurable_id'.sub (clip_measurable _)).pow_const 2).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact tail_point ht _
  refine (integral_mono hb hm (tail_point ht)).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (hi _) (hi _),he,neg_sq]
  rw [← two_mul,← mul_assoc,mul_right_comm _ _ (2:ℝ),mul_assoc,← Real.exp_add]
  ring_nf
  exact le_rfl

end OperatorPhaseRetrieval.Three

end

/-! A clipped last letter has zero mean and can be paired with an arbitrary prefix. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def Test.mul (a b : Test μ) : Test μ where
  val x := a.val x * b.val x
  level := a.level * b.level
  level_nonneg := mul_nonneg a.level_nonneg b.level_nonneg
  meas := a.meas.mul b.meas
  bound := by
    filter_upwards [a.bound,b.bound] with x ha hb
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) a.level_nonneg

theorem Test.mul_act (a b : Test μ) (f : L2 μ) : (a.mul b).act f = a.act (b.act f) := by
  apply Lp.ext
  filter_upwards [(a.mul b).act_ae f,a.act_ae (b.act f),b.act_ae f] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp [Test.mul,mul_assoc]

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) {A : Submodule ℝ T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem unit_law {x : T} (hx : ‖x‖ = 1) :
    HasLaw (W.G x) (gaussianReal 0 1) normalProduct := by
  have hh : ‖x‖₊ = 1 := by apply NNReal.eq; exact hx
  simpa [hh] using W.law x

def clipped (x : T) (L : ℝ) (hL : 0 ≤ L) : Test normalProduct where
  val ω := clip L (W.G x ω)
  level := L
  level_nonneg := hL
  meas := (clip_measurable _).comp (Lp.stronglyMeasurable _).measurable
  bound := Filter.Eventually.of_forall (fun _ => clip_bound hL _)

theorem based_act {f : C2} (hf : W.Based A f) (a : Test normalProduct)
    (ha : W.Based A (fun ω => (a.val ω : ℂ))) : W.Based A (a.act f) :=
  (ha.mul hf).congr (a.act_ae f).symm

def smallLetter (x : T) (L : ℝ) (hL : 0 ≤ L) := (W.clipped x L hL).act vacuum

theorem small_ae (x : T) (L : ℝ) (hL : 0 ≤ L) :
    (W.smallLetter x L hL : Paths → ℂ) =ᵐ[normalProduct] fun ω => (clip L (W.G x ω) : ℂ) := by
  filter_upwards [(W.clipped x L hL).act_ae vacuum,vacuum_ae] with ω he hv
  rw [smallLetter,he,hv,mul_one]
  rfl

theorem small_based {x : T} (hx : x ∈ A) (L : ℝ) (hL : 0 ≤ L) :
    W.Based A (W.smallLetter x L hL) := by
  exact ⟨fun z => (clip L (z ⟨x,hx⟩) : ℂ),
    ((clip_measurable _).comp (measurable_pi_apply _)).complex_ofReal,
    (W.small_ae x L hL).symm⟩

theorem small_centered {x : T} (hx : ‖x‖ = 1) (L : ℝ) (hL : 0 ≤ L) :
    ∫ ω, W.smallLetter x L hL ω ∂normalProduct = 0 := by
  rw [integral_congr_ae (W.small_ae x L hL),integral_complex_ofReal,
    clip_zero_mean (W.unit_law hx) hL,Complex.ofReal_zero]

theorem clipped_product {x : T} (hx : x ∈ Aᗮ) {f : C2} (hf : W.Based A f)
    (L : ℝ) (hL : 0 ≤ L) :
    (W.clipped x L hL).act f =
      pastProduct (W.smallLetter x L hL) f (hf.indep (W.small_based hx L hL)).symm := by
  apply Lp.ext
  filter_upwards [(W.clipped x L hL).act_ae f,W.small_ae x L hL,
    product_ae (hf.indep (W.small_based hx L hL)).symm] with ω he hs hp
  rw [hp,hs,he]
  rfl

theorem clipped_future {x : T} (hx : x ∈ Aᗮ) (hn : ‖x‖ = 1)
    {f : C2} (hf : W.Based A f) (L : ℝ) (hL : 0 ≤ L) :
    (W.clipped x L hL).act f ∈ (W.past A)ᗮ := by
  rw [W.clipped_product hx hf]
  intro y hy
  exact past_orthogonal _ _ _ _ (W.small_centered hn _ _)
    ((((W.mem_past A y).mp hy).inner hf).indep (W.small_based hx L hL)).symm

theorem clip_error {x : T} (hx : ‖x‖ = 1) {t : ℝ} (ht : 1 ≤ t) (hL : 0 ≤ 4*t) :
    ‖W.letter x - W.smallLetter x (4*t) hL‖^2 ≤ 32 * Real.exp (-(4*t^2)) := by
  let v := W.letter x - W.smallLetter x (4*t) hL
  have he : ‖v‖^2 = ∫ ω, (W.G x ω - clip (4*t) (W.G x ω))^2 ∂normalProduct := by
    have hh := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v v
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [MeasureTheory.L2.inner_def,← integral_re hh]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (W.letter x) (W.smallLetter x (4*t) hL),W.letter_ae x,
      W.small_ae x (4*t) hL] with ω ha hb hc
    unfold v
    rw [ha,Pi.sub_apply,hb,hc]
    rw [← Complex.ofReal_sub,inner_self_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hm : Measurable (fun z : ℝ => (z - clip (4*t) z)^2) :=
    (measurable_id'.sub (clip_measurable _)).pow_const _
  exact he.trans_le (((W.unit_law hx).integral_comp hm.aestronglyMeasurable).trans_le
    (gaussian_tail ht))

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! Exact factorization of the norm of the clipping error against a prefix. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem norm_product {x f : L2 μ} (h : IndepFun x f μ) :
    ‖pastProduct x f h‖ = ‖x‖ * ‖f‖ := by
  have hh := h.comp (φ := fun z : ℂ => ⟪z,z⟫_ℂ) (ψ := fun z : ℂ => ⟪z,z⟫_ℂ)
    (by fun_prop) (by fun_prop)
  have he := product_inner x x f f h h hh
  simp only [inner_self_eq_norm_sq_to_K] at he
  have ha : ‖pastProduct x f h‖^2 = (‖x‖ * ‖f‖)^2 := by
    rw [mul_pow]
    exact_mod_cast he
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ha

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : Submodule ℝ T} {C : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem Based.sub {x y : C2} (hx : W.Based A x) (hy : W.Based A y) :
    W.Based A (x-y : C2) :=
  (W.mem_past A _).mp ((W.past A).sub_mem ((W.mem_past A _).mpr hx)
    ((W.mem_past A _).mpr hy))

theorem clip_product_error (w : W.LastWord C) {L : ℝ} (hL : 0 ≤ L) :
    ‖W.value C w - (W.clipped w.last L hL).act w.past‖ =
      ‖W.letter w.last - W.smallLetter w.last L hL‖ * ‖w.past‖ := by
  have hb := (W.letter_based w.future).sub (W.small_based w.future L hL)
  have hi := (w.before.indep hb).symm
  rw [← norm_product hi]
  congr 1
  apply Lp.ext
  filter_upwards [value_ae w, (W.clipped w.last L hL).act_ae w.past,
    W.small_ae w.last L hL, product_ae hi, Lp.coeFn_sub (W.letter w.last)
      (W.smallLetter w.last L hL),
    Lp.coeFn_sub (W.value C w) ((W.clipped w.last L hL).act w.past)] with ω he ha hs hp hd hu
  rw [hu,hp,Pi.sub_apply,he,ha,hd,Pi.sub_apply,hs,sub_mul]
  rfl

theorem clip_product_bound (w : W.LastWord C) (hn : ‖w.last‖ = 1) {t : ℝ}
    (ht : 1 ≤ t) (hL : 0 ≤ 4*t) :
    ‖W.value C w - (W.clipped w.last (4*t) hL).act w.past‖ ≤
      (6 * Real.exp (-(2*t^2))) * ‖w.past‖ := by
  rw [clip_product_error]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  refine (W.clip_error hn ht hL).trans ?_
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,show -(2*t^2) + -(2*t^2) = -(4*t^2) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem clip_increment {a b : ℝ} (w : W.LastWord C) (hn : ‖w.last‖ = 1)
    (ht : w.time = a) (hab : a ≤ b) (hx : w.last ∈ C.cut b) {L : ℝ} (hL : 0 ≤ L)
    (z : C2) :
    ⟪(W.clipped w.last L hL).act w.past,z⟫_ℂ =
    ⟪(W.clipped w.last L hL).act w.past,W.pastPart (C.cut b) z -
      W.pastPart (C.cut a) z⟫_ℂ := by
  subst a
  have hb := (W.small_based hx L hL).mul (w.before.mono (C.mono hab))
  have hm := hb.congr (product_ae (w.before.indep (W.small_based w.future L hL)).symm).symm
  rw [← W.clipped_product w.future w.before] at hm
  have ho := W.clipped_future w.future hn w.before L hL
  have he := (W.past (C.cut w.time)).inner_right_of_mem_orthogonal
    ((W.mem_past _ _).mpr (W.prefix_based _ z)) ho
  rw [inner_sub_right,W.prefix_inner _ z _ hm, inner_eq_zero_symm.mp he, sub_zero]

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! The late-interval estimate in coefficient space. The two increments have
not yet been divided by their common scale. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

def increment (W : WhiteNoise T) (A : CutFamily T) (a b : ℝ) (z : C2) : C2 :=
  W.pastPart (A.cut b) z - W.pastPart (A.cut a) z

variable (I : W.Realization A)

theorem test_one {a b : ℝ} (hab : a ≤ b) (w : W.LastWord A)
    (ht : w.time = a) (hn : ‖w.last‖ = 1) (hx : w.last ∈ A.cut b)
    {t : ℝ} (h : 1 ≤ t) (hL : 0 ≤ 4*t) (g : C2) :
    ‖⟪w.past,contract (W.letter w.last) (I.coeff (W.increment A a b g))⟫_ℂ -
      ⟪(W.clipped w.last (4*t) hL).act w.past,g⟫_ℂ‖ ≤
      6 * Real.exp (-(2*t^2)) * ‖w.past‖ * ‖W.increment A a b g‖ := by
  rw [← I.pair_past, clip_increment w hn ht hab hx hL g, increment, ← inner_sub_left]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right (clip_product_bound w hn h hL) (norm_nonneg _))

/-- The factor 2 from taking a difference of two conditional expectations is
unnecessary when testing only against centered increments. -/
theorem late_test {a b : ℝ} (hab : a ≤ b) {x : T} (hn : ‖x‖ = 1)
    (hx : x ∈ (A.cut a)ᗮ) (hy : x ∈ A.cut b)
    (ψ : Test normalProduct) (hp : W.Based (A.cut a) (fun ω => (ψ.val ω : ℂ)))
    {t : ℝ} (h : 1 ≤ t) (f g : C2) :
    let u := W.pastPart (A.cut a) f
    let v := W.pastPart (A.cut a) g
    let X := W.increment A a b f
    let Y := W.increment A a b g
    |(⟪ψ.act u,contract (W.letter x) (I.coeff Y)⟫_ℂ -
      ⟪ψ.act v,contract (W.letter x) (I.coeff X)⟫_ℂ).im| ≤
      4*t * ψ.level * (angular f g + ‖f-u‖ * ‖g-v‖) +
        6 * Real.exp (-(2*t^2)) * (‖ψ.act u‖ * ‖Y‖ + ‖ψ.act v‖ * ‖X‖) := by
  intro u v X Y
  have hL : 0 ≤ 4*t := by linarith
  let m := W.clipped x (4*t) hL
  have hu : W.Based (A.cut a) (ψ.act u) := W.based_act (W.prefix_based _ _) ψ hp
  have hv : W.Based (A.cut a) (ψ.act v) := W.based_act (W.prefix_based _ _) ψ hp
  have ho : ⟪(m.mul ψ).act u,v⟫_ℂ = 0 := by
    rw [Test.mul_act,inner_eq_zero_symm]
    exact (W.past (A.cut a)).inner_right_of_mem_orthogonal
      ((W.mem_past _ v).mpr (W.prefix_based _ _)) (W.clipped_future hx hn hu _ _)
  have he := (m.mul ψ).late f g u v ho
  rw [Test.mul_act,Test.mul_act] at he
  let w : W.LastWord A := ⟨a,x,ψ.act u,hx,hu⟩
  let z : W.LastWord A := ⟨a,x,ψ.act v,hx,hv⟩
  have h₁ := (Complex.abs_im_le_norm _).trans (test_one I hab w rfl hn hy h hL g)
  have h₂ := (Complex.abs_im_le_norm _).trans (test_one I hab z rfl hn hy h hL f)
  change |(⟪m.act (ψ.act u),g⟫_ℂ - ⟪m.act (ψ.act v),f⟫_ℂ).im| ≤
      4*t * ψ.level * (angular f g + ‖f-u‖ * ‖g-v‖) at he
  simp only [w,z,Complex.sub_im,abs_le] at h₁ h₂
  rw [Complex.sub_im,abs_le] at he ⊢
  dsimp only [m,X,Y] at *
  constructor <;> linarith

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Conditional centering of the same-interval error uses an L² pairing,
without assuming a product of dependent L² functions is in L². -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem norm_letter (W : WhiteNoise T) (x : T) : ‖W.letter x‖ = ‖x‖ := by
  have he := W.letter_inner x x
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← RCLike.ofReal_pow] at he
  exact RCLike.ofReal_injective he

theorem past_norm (W : WhiteNoise T) (B : Submodule ℝ T) (z : C2) :
    ‖W.pastPart B z‖ ≤ ‖z‖ := by
  have he := W.prefix_inner B z _ (W.prefix_based B z)
  have hh := norm_inner_le_norm (𝕜 := ℂ) (W.pastPart B z) z
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hh
  nlinarith [norm_nonneg z]

theorem past_error (W : WhiteNoise T) (B : Submodule ℝ T) (z : C2) :
    ‖z - W.pastPart B z‖ ≤ ‖z‖ := by
  have ho : ⟪W.pastPart B z,z - W.pastPart B z⟫_ℂ = 0 := by
    rw [inner_sub_right,W.prefix_inner B z _ (W.prefix_based B z),sub_self]
  have hh := norm_add_sq (𝕜 := ℂ) (W.pastPart B z) (z - W.pastPart B z)
  rw [ho,map_zero,add_sub_cancel] at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [sq_nonneg ‖W.pastPart B z‖]

namespace Realization
variable (I : W.Realization A)

theorem contract_past (b : ℝ) (x : T) (z : C2) :
    contract (W.letter x) (I.coeff (W.pastPart (A.cut b) z)) ∈ W.past (A.cut b) := by
  let L := (contract (W.letter x)).comp (I.coeffL.comp (W.past (A.cut b)).starProjection)
  let P := (W.past (A.cut b)).starProjection
  apply Submodule.starProjection_eq_self_iff.mp
  apply I.ext_words (P.comp L) L _ _ z
  · have he : L vacuum = 0 := by
      change contract _ (I.coeff ((W.past (A.cut b)).starProjection vacuum)) = 0
      rw [Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _),I.coeff_vacuum,map_zero]
    rw [ContinuousLinearMap.comp_apply,he,map_zero]
  · intro w
    rw [ContinuousLinearMap.comp_apply]
    apply Submodule.starProjection_eq_self_iff.mpr
    change contract (W.letter x) (I.coeff (W.pastPart (A.cut b) (W.value A w))) ∈ _
    rw [w.pastPart_value, I.coeff_word, contract_tens,W.letter_inner]
    rcases le_total w.time b with h|h
    · exact (W.past (A.cut b)).smul_mem _ ((W.mem_past _ _).mpr (w.before.mono (A.mono h)))
    · have h₀ : (w.stop b).last = 0 :=
        (A.cut b).starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le (A.mono h) w.future)
      rw [h₀,inner_zero_right,Complex.ofReal_zero,zero_smul]
      exact zero_mem _

def discrepancy (x : T) (L : ℝ) (hL : 0 ≤ L) (z : C2) :=
  (W.clipped x L hL).act z - contract (W.letter x) (I.coeff z)

theorem discrepancy_bound {x : T} (hn : ‖x‖ = 1) {L : ℝ} (hL : 0 ≤ L) (z : C2) :
    ‖I.discrepancy x L hL z‖ ≤ (L+1)*‖z‖ := by
  rw [discrepancy,add_mul,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((W.clipped x L hL).act_bound _) ?_)
  refine (contract_norm _ _).trans ?_
  rw [W.norm_letter,hn,one_mul]
  exact I.norm_coeff _

theorem discrepancy_past {x : T} {b : ℝ} (hx : x ∈ A.cut b)
    {z : C2} (hz : z ∈ W.past (A.cut b)) {L : ℝ} (hL : 0 ≤ L) :
    I.discrepancy x L hL z ∈ W.past (A.cut b) := by
  apply (W.past (A.cut b)).sub_mem
  · apply (W.mem_past _ _).mpr
    exact W.based_act ((W.mem_past _ _).mp hz) _
      ((W.small_based hx L hL).congr (W.small_ae x L hL))
  · have hh := I.contract_past b x z
    rwa [pastPart,Submodule.starProjection_eq_self_iff.mpr hz] at hh

theorem discrepancy_mean {x : T} {a : ℝ} (hx : x ∈ (A.cut a)ᗮ) (hn : ‖x‖ = 1)
    {t : ℝ} (ht : 1 ≤ t) (hL : 0 ≤ 4*t) (z : C2) :
    ‖W.pastPart (A.cut a) (I.discrepancy x (4*t) hL z)‖ ≤
      6 * Real.exp (-(2*t^2)) * ‖z‖ := by
  let m := W.clipped x (4*t) hL
  let d := I.discrepancy x (4*t) hL z
  let y := W.pastPart (A.cut a) d
  let w : W.LastWord A := ⟨a,x,y,hx,W.prefix_based _ _⟩
  have he : ⟪y,y⟫_ℂ = ⟪m.act y - W.value A w,z⟫_ℂ := by
    change ⟪y,W.pastPart (A.cut a) d⟫_ℂ = _
    rw [W.prefix_inner _ _ _ (W.prefix_based _ d),inner_sub_left,I.pair_past,m.symmetric]
    exact inner_sub_right _ _ _
  have hh := norm_inner_le_norm (𝕜 := ℂ) (m.act y - W.value A w) z
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),norm_sub_rev] at hh
  have hu : ‖y‖^2 ≤ 6 * Real.exp (-(2*t^2)) * ‖y‖ * ‖z‖ :=
    hh.trans (mul_le_mul_of_nonneg_right (clip_product_bound w hn ht hL) (norm_nonneg _))
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with h|h
  · rw [← h]; positivity
  · exact (mul_le_mul_iff_right₀ h).mp (by linarith)

end Realization
end OperatorPhaseRetrieval.Three.WhiteNoise

end
