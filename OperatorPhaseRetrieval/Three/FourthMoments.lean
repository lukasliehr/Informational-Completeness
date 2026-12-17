import OperatorPhaseRetrieval.Three.Clipping

/-! Fourth moments of sums under vanishing mixed odd moments. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Fourth (μ : Measure Ω) (f : Ω → ℝ) (r : ℝ) : Prop where
  meas : Measurable f
  nonneg : 0 ≤ r
  finite : Integrable (fun ω => (f ω)^4) μ
  bound : (∫ ω, (f ω)^4 ∂μ) ≤ r^2

namespace Fourth
variable {f g : Ω → ℝ} {a b : ℝ}

theorem mixed (hf : Fourth μ f a) (hg : Fourth μ g b) :
    Integrable (fun ω => (f ω)^3 * g ω) μ := by
  refine (hf.finite.add hg.finite).mono'
    (((hf.meas.pow_const 3).mul hg.meas).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow]
  rcases le_total |g ω| |f ω| with h|h
  · refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |f ω|^3)).trans ?_
    rw [← pow_succ,show (3:ℕ)+1 = 4 by rfl,Even.pow_abs (by decide : Even 4)]
    exact le_add_of_nonneg_right (by positivity)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 3)
      (abs_nonneg _)).trans ?_
    rw [← pow_succ,show (3:ℕ)+1 = 4 by rfl,Even.pow_abs (by decide : Even 4)]
    exact le_add_of_nonneg_left (by positivity)

def square (hf : Fourth μ f a) : Lp ℝ 2 μ :=
  let v : Ω → ℝ := fun ω => (f ω)^2
  have hh : MemLp v 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ((hf.meas.pow_const 2).aestronglyMeasurable)).mpr
    simp only [Real.norm_eq_abs,sq_abs,← pow_mul]
    exact hf.finite
  hh.toLp _

theorem square_ae (hf : Fourth μ f a) :
    ⇑hf.square =ᵐ[μ] fun ω => (f ω)^2 := by
  unfold square
  exact MemLp.coeFn_toLp _

theorem square_bound (hf : Fourth μ f a) : ‖hf.square‖ ≤ a := by
  apply le_of_sq_le_sq _ hf.nonneg
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  refine Eq.trans_le (integral_congr_ae ?_) hf.bound
  filter_upwards [hf.square_ae] with ω he
  rw [he,Real.inner_apply]
  ring

theorem cross (hf : Fourth μ f a) (hg : Fourth μ g b) :
    Integrable (fun ω => (f ω)^2 * (g ω)^2) μ ∧
      (∫ ω, (f ω)^2 * (g ω)^2 ∂μ) ≤ a*b := by
  have hh : (fun ω => ⟪hf.square ω,hg.square ω⟫_ℝ) =ᵐ[μ]
      fun ω => (f ω)^2 * (g ω)^2 := by
    filter_upwards [hf.square_ae,hg.square_ae] with ω he he'
    rw [Real.inner_apply,he,he',mul_comm]
  refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) _ _).congr hh,?_⟩
  rw [← integral_congr_ae hh,← MeasureTheory.L2.inner_def]
  exact ((le_abs_self _).trans (show |⟪hf.square,hg.square⟫_ℝ| ≤ ‖hf.square‖ * ‖hg.square‖ by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) hf.square hg.square)).trans
    (mul_le_mul hf.square_bound hg.square_bound (norm_nonneg _) hf.nonneg)

theorem add (hf : Fourth μ f a) (hg : Fourth μ g b)
    (h₁ : ∫ ω, (f ω)^3 * g ω ∂μ = 0)
    (h₃ : ∫ ω, (g ω)^3 * f ω ∂μ = 0) :
    Fourth μ (fun ω => f ω + g ω) (a + 3*b) := by
  have he : (fun ω => (f ω + g ω)^4) =
      fun ω => (f ω)^4 + 4*((f ω)^3*g ω) + 6*((f ω)^2*(g ω)^2) +
        4*((g ω)^3*f ω) + (g ω)^4 := by funext; ring
  have h₀ := hf.finite
  have hx := (hf.mixed hg).const_mul 4
  have hy := (hf.cross hg).1.const_mul 6
  have hz := (hg.mixed hf).const_mul 4
  refine ⟨hf.meas.add hg.meas, add_nonneg hf.nonneg (mul_nonneg (by norm_num) hg.nonneg),?_,?_⟩
  · rw [he]
    exact ((((h₀.add hx).add hy).add hz).add hg.finite)
  · rw [he,integral_add (((h₀.fun_add hx).fun_add hy).fun_add hz) hg.finite,
      integral_add ((h₀.fun_add hx).fun_add hy) hz,integral_add (h₀.fun_add hx) hy,integral_add h₀ hx,
      integral_const_mul,integral_const_mul,integral_const_mul,h₁,h₃]
    nlinarith [hf.bound,hg.bound,(hf.cross hg).2]

end Fourth
end OperatorPhaseRetrieval.Three

end

/-! A uniform moment constant from one standard normal. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

theorem Fourth.product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {a b : ℝ} (hf : Fourth μ f a) (hg : Fourth μ g b)
    (hi : IndepFun f g μ) : Fourth μ (fun x => f x * g x) (a*b) := by
  have hh : IndepFun (fun ω => f ω ^ 4) (fun ω => g ω ^ 4) μ := hi.comp (φ := fun x : ℝ => x^4) (ψ := fun x : ℝ => x^4)
    (by fun_prop) (by fun_prop)
  refine ⟨hf.meas.mul hg.meas,mul_nonneg hf.nonneg hg.nonneg,?_,?_⟩
  · simp only [mul_pow]
    exact hh.integrable_mul hf.finite hg.finite
  · simp only [mul_pow]
    rw [hh.integral_fun_mul_eq_mul_integral hf.finite.aestronglyMeasurable
      hg.finite.aestronglyMeasurable]
    exact mul_le_mul hf.bound hg.bound (integral_nonneg (fun _ => by positivity)) (sq_nonneg _)

def normalConstant : ℝ := Real.sqrt (∫ x, x^4 ∂gaussianReal 0 1)

theorem normalConstant_nonneg : 0 ≤ normalConstant := Real.sqrt_nonneg _

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T)

theorem G_meas (x : T) : Measurable (W.G x) := (Lp.stronglyMeasurable _).measurable

theorem G_fourth (x : T) : Fourth normalProduct (W.G x) (normalConstant * ‖x‖^2) := by
  have hm : MemLp (W.G x) (↑(4:ℕ)) normalProduct :=
    (W.law x).hasGaussianLaw.memLp (by norm_num)
  have hi := hm.integrable_norm_pow (by decide)
  simp only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] at hi
  refine ⟨W.G_meas _,mul_nonneg normalConstant_nonneg (sq_nonneg _),hi,?_⟩
  by_cases hx : x = 0
  · subst x
    have he : (fun ω => (W.G 0 ω)^4) =ᵐ[normalProduct] (fun _ => (0:ℝ)) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 normalProduct] with ω ho
      rw [map_zero,ho]; norm_num
    rw [integral_congr_ae he]
    simp
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hc : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  have hs : (fun ω => (W.G x ω)^4) =ᵐ[normalProduct] fun ω => ‖x‖^4 * (W.G y ω)^4 := by
    have hh := Lp.coeFn_smul ‖x‖ (W.G y)
    rw [← W.G.map_smul,hc] at hh
    filter_upwards [hh] with ω h
    rw [h,Pi.smul_apply,smul_eq_mul,mul_pow]
  have hl := (W.unit_law hy).integral_comp (f := fun z : ℝ => z^4) (by fun_prop)
  have hn : normalConstant^2 = ∫ z, z^4 ∂gaussianReal 0 1 :=
    Real.sq_sqrt (integral_nonneg (fun _ => by positivity))
  rw [integral_congr_ae hs,integral_const_mul,mul_pow,hn]
  simp only [Function.comp_def] at hl
  rw [hl]
  exact le_of_eq (by ring)

theorem G_cube (x : T) : ∫ ω, W.G x ω ^ 3 ∂normalProduct = 0 := by
  have hn := gaussianReal_neg (W.law x)
  rw [neg_zero] at hn
  have he := ((W.law x).integral_comp (f := fun z : ℝ => z^3) (by fun_prop)).trans
    (hn.integral_comp (f := fun z : ℝ => z^3) (by fun_prop)).symm
  simp only [Function.comp_def,Pi.neg_apply,Odd.neg_pow (by decide : Odd 3),integral_neg] at he
  linarith

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! Adding one passive letter times an active letter costs a fixed multiple
of its variance. No independence of the active letters from one another is required. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T}

theorem fourth_step {x y : T} (hx : ‖x‖ = 1)
    {Z : Paths → ℝ} {a : ℝ} (hz : Fourth normalProduct Z a)
    (hi : IndepFun (W.G x) (fun ω => (Z ω,W.G y ω)) normalProduct) :
    Fourth normalProduct (fun ω => Z ω + W.G x ω * W.G y ω)
      (a + 3*normalConstant^2 * ‖y‖^2) := by
  have hxy : IndepFun (W.G x) (W.G y) normalProduct := hi.comp measurable_id measurable_snd
  have hh := (W.G_fourth x).product (W.G_fourth y) hxy
  rw [hx] at hh
  have h₁ : ∫ ω, Z ω ^ 3 * (W.G x ω * W.G y ω) ∂normalProduct = 0 := by
    have hu : IndepFun (W.G x) (fun ω => Z ω ^ 3 * W.G y ω) normalProduct :=
      hi.comp measurable_id (φ := id) (ψ := fun p : ℝ × ℝ => p.1 ^ 3 * p.2) (by fun_prop)
    have hm := (hz.meas.pow_const 3).mul (W.G_meas y)
    have he := hu.integral_fun_mul_eq_mul_integral (W.G_meas x).aestronglyMeasurable
      hm.aestronglyMeasurable
    rw [W.mean,zero_mul] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards with ω
    ring
  have h₃ : ∫ ω, (W.G x ω * W.G y ω)^3 * Z ω ∂normalProduct = 0 := by
    have hu : IndepFun (fun ω => W.G x ω ^ 3) (fun ω => W.G y ω ^ 3 * Z ω) normalProduct :=
      hi.comp (φ := fun t : ℝ => t^3) (ψ := fun p : ℝ × ℝ => p.2 ^ 3 * p.1)
        (by fun_prop) (by fun_prop)
    have hm := ((W.G_meas y).pow_const 3).mul hz.meas
    have he := hu.integral_fun_mul_eq_mul_integral
      ((W.G_meas x).pow_const 3).aestronglyMeasurable hm.aestronglyMeasurable
    rw [W.G_cube,zero_mul] at he
    simpa only [mul_pow,mul_assoc] using he
  convert hz.add hh h₁ h₃ using 1
  ring

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! A dimension-free fourth moment bound on a rectangular product of two
orthogonal Gaussian subspaces. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T)

def bilinear (s : Finset ι) (x y : ι → T) (ω : Paths) : ℝ :=
  ∑ i ∈ s, W.G (x i) ω * W.G (y i) ω

theorem indep_bilinear (s : Finset ι) (x y : ι → T) (i : ι)
    (hx : ∀ j ∈ s, ⟪x i,x j⟫_ℝ = 0) (hy : ∀ j, ⟪x i,y j⟫_ℝ = 0) :
    IndepFun (W.G (x i)) (fun ω => (W.bilinear s x y ω,W.G (y i) ω)) normalProduct := by
  classical
  let f : ι ⊕ ι → T := Sum.elim (fun j => if j ∈ s then x j else 0) y
  have he (j : ι ⊕ ι) : ⟪x i,f j⟫_ℝ = 0 := by
    cases j with
    | inl j =>
      by_cases h : j ∈ s
      · simp [f,h,hx j h]
      · simp [f,h]
    | inr j => exact hy j
  let φ (r : ι ⊕ ι → ℝ) :=
    (∑ j ∈ s, r (.inl j) * r (.inr j),r (.inr i))
  have hm : Measurable φ := by unfold φ; fun_prop
  have hh := W.independent (fun _ : Unit => x i) f (fun _ => he)
  have heq : φ ∘ (fun ω j => W.G (f j) ω) =
      fun ω => (W.bilinear s x y ω,W.G (y i) ω) := by
    funext ω
    apply Prod.ext
    · change ∑ j ∈ s, W.G (f (.inl j)) ω * W.G (f (.inr j)) ω = _
      apply Finset.sum_congr rfl
      intro j hj
      simp [f,hj]
    · rfl
  rw [← heq]
  exact hh.comp (measurable_pi_apply ()) hm

theorem fourth_bilinear (s : Finset ι) (x y : ι → T) (hx : Orthonormal ℝ x)
    (hy : ∀ i j, ⟪x i,y j⟫_ℝ = 0) :
    Fourth normalProduct (W.bilinear s x y) (3*normalConstant^2 * ∑ i ∈ s, ‖y i‖^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold bilinear
    simp only [Finset.sum_empty,mul_zero]
    exact ⟨measurable_const, le_rfl,by simp,by simp⟩
  | @insert i s hi ih =>
    have hu := W.indep_bilinear s x y i
      (fun j hj => hx.2 (fun h => hi (h ▸ hj))) (hy i)
    have hh := fourth_step (hx.1 i) ih hu
    have he : W.bilinear (insert i s) x y =
        fun ω => W.bilinear s x y ω + W.G (x i) ω * W.G (y i) ω := by
      funext ω
      rw [bilinear,Finset.sum_insert hi,add_comm]
      rfl
    rw [he,Finset.sum_insert hi,mul_add,add_comm]
    exact hh

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Uniform smallness of pairings with fourth-moment bounded tests. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def massOne (f : L2 μ) := ∫ x, ‖f x‖ ∂μ

omit [IsFiniteMeasure μ] in
theorem massOne_nonneg (f : L2 μ) : 0 ≤ massOne f :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem massOne_le (f : L2 μ) [IsProbabilityMeasure μ] : massOne f ≤ ‖f‖ := by
  let v := Lp.const 2 μ (1:ℝ)
  have he : massOne f = ⟪v,magnitude f⟫_ℝ := by
    rw [massOne,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1:ℝ),magnitude_coeFn f] with x hv hf
    unfold v
    rw [Real.inner_apply,hv,hf]
    simp
  have hn : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    calc
      _ = ∫ _x : X, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with x hx
        unfold v
        rw [Real.inner_apply,hx]
        simp
      _ = _ := by simp
  rw [he]
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs,hn,one_mul,mag_norm] using
    norm_inner_le_norm (𝕜 := ℝ) v (magnitude f)

theorem test_fourth (f z : L2 μ) {a R : ℝ} (hR : 0 < R)
    {g : X → ℝ} (hg : Fourth μ g a) (hz : ∀ᵐ x ∂μ, ‖z x‖ = |g x|) :
    ‖⟪z,f⟫_ℂ‖ ≤ R * massOne f + R⁻¹ * (a * ‖f‖) := by
  let b := magnitude f
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) hg.square b
  have hf := ((Lp.memLp f).integrable (by norm_num)).norm
  have hh : ⟪hg.square,b⟫_ℝ ≤ a * ‖f‖ := by
    refine (le_abs_self _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hg.square_bound
      (norm_nonneg _)))
    simpa only [b,Real.norm_eq_abs,mag_norm] using norm_inner_le_norm (𝕜 := ℝ) hg.square b
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity)))
  rw [MeasureTheory.L2.inner_def,massOne,MeasureTheory.L2.inner_def,
    ← integral_const_mul,← integral_const_mul,← integral_add (hf.const_mul R) (hi.const_mul R⁻¹)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) z f).norm
    ((hf.const_mul R).fun_add (hi.const_mul R⁻¹)) ?_)
  filter_upwards [hz,hg.square_ae,magnitude_coeFn f] with x hx hs hb
  refine (norm_inner_le_norm (𝕜 := ℂ) (z x) (f x)).trans ?_
  dsimp only [b]
  rw [hx,Real.inner_apply,hs,hb]
  have h : |g x| ≤ R + R⁻¹ * (g x)^2 := by
    apply (mul_le_mul_iff_right₀ hR).mp
    rw [mul_add,mul_inv_cancel_left₀ hR.ne']
    nlinarith [sq_nonneg (R - |g x|),sq_abs (g x)]
  linarith [mul_le_mul_of_nonneg_right h (norm_nonneg (f x))]

end OperatorPhaseRetrieval.Three

end

/-! The constant term is controlled by the integral norm. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem vacuum_test (f : C2) : ‖⟪vacuum,f⟫_ℂ‖ ≤ massOne f := by
  rw [MeasureTheory.L2.inner_def]
  have he : (fun ω => ⟪vacuum ω,f ω⟫_ℂ) =ᵐ[normalProduct] f := by
    filter_upwards [vacuum_ae] with ω h
    simp [h,RCLike.inner_apply]
  rw [integral_congr_ae he]
  exact norm_integral_le_integral_norm _

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Passive-active Gaussian rectangles. The two coordinate subspaces
are orthogonal and need not be ordered in time. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) {A : Submodule ℝ T}
local notation "C2" => Lp ℂ 2 normalProduct

def rect (x : Aᗮ) (y : A) : C2 :=
  pastProduct (W.letter x.val) (W.letter y.val)
    ((W.letter_based y.property).indep (W.letter_based x.property)).symm

theorem rect_ae (x : Aᗮ) (y : A) : (W.rect x y : Paths → ℂ) =ᵐ[normalProduct]
    fun ω => (W.letter x.val ω * W.letter y.val ω) := product_ae _

theorem rect_inner (x u : Aᗮ) (y v : A) :
    ⟪W.rect x y,W.rect u v⟫_ℂ = ((⟪x,u⟫_ℝ : ℂ) * (⟪y,v⟫_ℝ : ℂ)) := by
  have hh := (((W.letter_based y.property).inner (W.letter_based v.property)).indep
    ((W.letter_based x.property).inner (W.letter_based u.property))).symm
  rw [rect,rect,product_inner _ _ _ _ _ _ hh,W.letter_inner,W.letter_inner]
  rfl

theorem rect_norm (x : Aᗮ) (y : A) : ‖W.rect x y‖ = ‖x‖ * ‖y‖ := by
  rw [rect,norm_product,W.norm_letter,W.norm_letter]
  rfl

theorem rect_add (x : Aᗮ) (y v : A) :
    W.rect x (y+v) = W.rect x y + W.rect x v := by
  apply Lp.ext
  filter_upwards [W.rect_ae x (y+v), W.rect_ae x y,W.rect_ae x v,
    Lp.coeFn_add (W.rect x y) (W.rect x v),Lp.coeFn_add (W.letter y.val) (W.letter v.val)]
    with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,Submodule.coe_add,W.letter_add,h₅,Pi.add_apply,mul_add]

theorem rect_add_left (x u : Aᗮ) (y : A) :
    W.rect (x+u) y = W.rect x y + W.rect u y := by
  apply Lp.ext
  filter_upwards [W.rect_ae (x+u) y, W.rect_ae x y,W.rect_ae u y,
    Lp.coeFn_add (W.rect x y) (W.rect u y),Lp.coeFn_add (W.letter x.val) (W.letter u.val)]
    with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,Submodule.coe_add,W.letter_add,h₅,Pi.add_apply,add_mul]

theorem letter_smul (x : T) (c : ℝ) : W.letter (c • x) = c • W.letter x := by
  apply Lp.ext
  filter_upwards [W.letter_ae (c • x),W.letter_ae x,
    Lp.coeFn_smul c (W.letter x),Lp.coeFn_smul c (W.G x)] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₃,Pi.smul_apply,h₂,W.G.map_smul,h₄,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.real_smul]

theorem rect_smul (x : Aᗮ) (y : A) (c : ℝ) :
    W.rect x (c • y) = c • W.rect x y := by
  apply Lp.ext
  filter_upwards [W.rect_ae x (c • y),W.rect_ae x y,Lp.coeFn_smul c (W.rect x y),
    Lp.coeFn_smul c (W.letter y.val)] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₃,Pi.smul_apply,h₂,Submodule.coe_smul,W.letter_smul,h₄,Pi.smul_apply,mul_smul_comm]

def rectLeft (y : A) : Aᗮ →L[ℝ] C2 :=
  LinearMap.mkContinuous
    {toFun := fun x => W.rect x y
     map_add' := fun x u => W.rect_add_left x u y
     map_smul' := by
       intro c x
       apply Lp.ext
       filter_upwards [W.rect_ae (c • x) y,W.rect_ae x y,Lp.coeFn_smul c (W.rect x y),
         Lp.coeFn_smul c (W.letter x.val)] with ω h₁ h₂ h₃ h₄
       rw [RingHom.id_apply,h₁,h₃,Pi.smul_apply,h₂,Submodule.coe_smul,W.letter_smul,h₄,
         Pi.smul_apply,smul_mul_assoc]}
    ‖y‖ (fun x => (W.rect_norm x y).trans_le (mul_comm _ _).le)

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Algebraic real span with an orthonormal passive index. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) {A : Submodule ℝ T} (x : ι → Aᗮ)
local notation "C2" => Lp ℂ 2 normalProduct

theorem rect_zero (u : Aᗮ) : W.rect u (0:A) = 0 := by
  apply norm_eq_zero.mp
  rw [rect_norm,norm_zero,mul_zero]

def series (s : Finset ι) (y : ι → A) := ∑ i ∈ s, W.rect (x i) (y i)

theorem series_mono {s t : Finset ι} (h : s ⊆ t) {y : ι → A} (hy : ∀ i ∉ s, y i = 0) :
    W.series x s y = W.series x t y := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [hy i hi,W.rect_zero]

def rectSpan : Submodule ℝ C2 where
  carrier := {u | ∃ (s : Finset ι) (y : ι → A), (∀ i ∉ s, y i = 0) ∧ W.series x s y = u}
  zero_mem' := ⟨∅,fun _ => 0,by simp [series]⟩
  add_mem' := by
    classical
    rintro u v ⟨s,y,hy,rfl⟩ ⟨t,z,hz,rfl⟩
    refine ⟨s ∪ t,y+z,?_,?_⟩
    · intro i hi
      rw [Finset.mem_union,not_or] at hi
      rw [Pi.add_apply,hy i hi.1,hz i hi.2,add_zero]
    · rw [W.series_mono x (Finset.subset_union_left (s₂ := t)) hy,
        W.series_mono x (Finset.subset_union_right (s₁ := s)) hz]
      simp only [series,Pi.add_apply,W.rect_add,Finset.sum_add_distrib]
  smul_mem' := by
    rintro c u ⟨s,y,hy,rfl⟩
    refine ⟨s,c • y,fun i hi => by rw [Pi.smul_apply,hy i hi,smul_zero],?_⟩
    simp only [series,Pi.smul_apply,W.rect_smul,Finset.smul_sum]

theorem rect_mem (i : ι) (y : A) : W.rect (x i) y ∈ W.rectSpan x := by
  classical
  exact ⟨{i},Pi.single i y,fun j hj => Pi.single_eq_of_ne (by simpa using hj) _,by simp [series]⟩

theorem series_norm (hx : Orthonormal ℝ x) (s : Finset ι) (y : ι → A) :
    ‖W.series x s y‖^2 = ∑ i ∈ s, ‖y i‖^2 := by
  classical
  have he : ⟪W.series x s y,W.series x s y⟫_ℂ = ((∑ i ∈ s, ‖y i‖^2 : ℝ) : ℂ) := by
    rw [series,sum_inner,Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi,W.rect_inner,real_inner_self_eq_norm_sq,
      hx.1 i,real_inner_self_eq_norm_sq]
    · simp
    · intro j _ hj
      rw [W.rect_inner,hx.2 hj.symm,Complex.ofReal_zero,zero_mul]
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at he
  exact RCLike.ofReal_injective he

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! A common linear bound on all finite passive-active tests. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) {A : Submodule ℝ T} (x : ι → Aᗮ)
local notation "C2" => Lp ℂ 2 normalProduct

theorem series_ae (s : Finset ι) (y : ι → A) :
    (W.series x s y : Paths → ℂ) =ᵐ[normalProduct]
      fun ω => (W.bilinear s (fun i => (x i).val) (fun i => (y i).val) ω : ℂ) := by
  have hh (i : ι) : ∀ᵐ ω ∂normalProduct,
      W.rect (x i) (y i) ω = ((W.G (x i).val ω * W.G (y i).val ω : ℝ) : ℂ) := by
    filter_upwards [W.rect_ae (x i) (y i), W.letter_ae (x i).val,
      W.letter_ae (y i).val] with ω hr ha hb
    rw [hr,ha,hb,Complex.ofReal_mul]
  have heq : ∀ᵐ ω ∂normalProduct, ∀ i ∈ (s : Set ι),
      W.rect (x i) (y i) ω = ((W.G (x i).val ω * W.G (y i).val ω : ℝ) : ℂ) :=
    (ae_ball_iff s.countable_toSet).mpr (fun i _ => hh i)
  filter_upwards [Lp.coeFn_finsetSum s (fun i => W.rect (x i) (y i)), heq] with ω hp h
  unfold series
  rw [hp,Finset.sum_apply,bilinear,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

def rectBound (f : C2) (R : ℝ) :=
  R * massOne f + R⁻¹ * (3*normalConstant^2 * ‖f‖)

theorem rectSpan_test (hx : Orthonormal ℝ x) (f : C2) {R : ℝ} (hR : 0 < R)
    {z : C2} (hz : z ∈ W.rectSpan x) :
    ‖⟪z,f⟫_ℂ‖ ≤ rectBound f R * ‖z‖ := by
  obtain ⟨s,y,_,rfl⟩ := hz
  let z := W.series x s y
  by_cases he : z = 0
  · change ‖⟪z,f⟫_ℂ‖ ≤ _ * ‖z‖
    simp [he]
  have ho : Orthonormal ℝ (fun i => (x i).val) := ⟨hx.1,hx.2⟩
  have ha (i j : ι) : ⟪(x i).val,(y j).val⟫_ℝ = 0 :=
    inner_eq_zero_symm.mp (A.inner_right_of_mem_orthogonal (y j).property (x i).property)
  have hg := W.fourth_bilinear s _ _ ho ha
  have hm := W.series_norm x hx s y
  have h := test_fourth f z (mul_pos hR (norm_pos_iff.mpr he)) hg (by
    filter_upwards [W.series_ae x s y] with ω hv
    unfold z
    rw [hv,Complex.norm_real,Real.norm_eq_abs])
  change ‖⟪z,f⟫_ℂ‖ ≤ R * ‖z‖ * massOne f +
      (R * ‖z‖)⁻¹ * (3 * normalConstant ^ 2 * (∑ i ∈ s, ‖y i‖ ^ 2) * ‖f‖) at h
  rw [← hm] at h
  refine h.trans_eq ?_
  unfold rectBound
  change _ = _ * ‖z‖
  change ‖z‖ ^ 2 = _ at hm
  have hn := norm_ne_zero_iff.mpr he
  dsimp only [z] at *
  field_simp

theorem rectSpan_real {z : C2} (hz : z ∈ W.rectSpan x) :
    ∀ᵐ ω ∂normalProduct, (z ω).im = 0 := by
  obtain ⟨s,y,_,rfl⟩ := hz
  filter_upwards [W.series_ae x s y] with ω hv
  rw [hv,Complex.ofReal_im]

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Complexification of a space of real-valued L² tests. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem split_real_tests {M : Submodule ℝ (L2 μ)} {z : L2 μ}
    (h : z ∈ Submodule.span ℂ (M : Set (L2 μ))) :
    ∃ u ∈ M, ∃ v ∈ M, z = u + Complex.I • v := by
  refine Submodule.span_induction (p := fun z _ => ∃ u ∈ M, ∃ v ∈ M, z = u + Complex.I • v)
    ?_ ?_ ?_ ?_ h
  · intro x hx
    exact ⟨x,hx,0,M.zero_mem,by simp⟩
  · exact ⟨0,M.zero_mem,0,M.zero_mem,by simp⟩
  · rintro a b _ _ ⟨u,hu,v,hv,rfl⟩ ⟨x,hx,y,hy,rfl⟩
    exact ⟨u+x,M.add_mem hu hx,v+y,M.add_mem hv hy,by rw [smul_add]; abel⟩
  · rintro c a _ ⟨u,hu,v,hv,rfl⟩
    refine ⟨_, M.sub_mem (M.smul_mem c.re hu) (M.smul_mem c.im hv),
      _, M.add_mem (M.smul_mem c.im hu) (M.smul_mem c.re hv),?_⟩
    have hs (r : ℝ) (x : L2 μ) : r • x = (r:ℂ) • x := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul r x,Lp.coeFn_smul (r:ℂ) x] with ω hr hc
      rw [hr,hc,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
    rw [hs c.re u,hs c.im v,hs c.im u,hs c.re v]
    have he : c * Complex.I = -(c.im:ℂ) + (c.re:ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    rw [smul_add,smul_smul,he]
    conv_lhs => lhs; lhs; rw [← Complex.re_add_im c]
    module

theorem real_tests_energy {u v : L2 μ}
    (hu : ∀ᵐ ω ∂μ, (u ω).im = 0) (hv : ∀ᵐ ω ∂μ, (v ω).im = 0) :
    ‖u + Complex.I • v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  have he : (⟪u,v⟫_ℂ).im = 0 := by
    rw [MeasureTheory.L2.inner_def,← RCLike.im_to_complex,
      ← integral_im (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,hv] with ω hx hy
    simp [RCLike.inner_apply,hx,hy]
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,RCLike.re_to_complex,Complex.mul_re,
    Complex.I_re,Complex.I_im,he,norm_smul,Complex.norm_I]
  ring

theorem complex_tests {M : Submodule ℝ (L2 μ)}
    (hr : ∀ u ∈ M, ∀ᵐ ω ∂μ, (u ω).im = 0) (f : L2 μ) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ u ∈ M, ‖⟪u,f⟫_ℂ‖ ≤ K * ‖u‖)
    {z : L2 μ} (hz : z ∈ (Submodule.span ℂ (M : Set (L2 μ))).topologicalClosure) :
    ‖⟪z,f⟫_ℂ‖ ≤ (2*K) * ‖z‖ := by
  have hc : IsClosed {z : L2 μ | ‖⟪z,f⟫_ℂ‖ ≤ (2*K) * ‖z‖} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_const.mul continuous_norm)
  refine closure_minimal ?_ hc hz
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := split_real_tests ht
  have he := real_tests_energy (hr u hu) (hr v hv)
  have hn : ‖u‖ ≤ ‖u+Complex.I • v‖ :=
    le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have hm : ‖v‖ ≤ ‖u+Complex.I • v‖ :=
    le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  change ‖⟪u+Complex.I • v,f⟫_ℂ‖ ≤ _
  rw [inner_add_left,inner_smul_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,RCLike.norm_conj,Complex.norm_I,one_mul]
  linarith [hb u hu,hb v hv,mul_le_mul_of_nonneg_left hn hk,mul_le_mul_of_nonneg_left hm hk]

end OperatorPhaseRetrieval.Three

end

/-! Uniform control on the complete passive-active product subspace. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) (A : Submodule ℝ T)
local notation "C2" => Lp ℂ 2 normalProduct

abbrev rectangles := generated (fun p : Aᗮ × A => W.rect p.1 p.2)

theorem rectangles_le (x : HilbertBasis ι ℝ Aᗮ) :
    W.rectangles A ≤ (Submodule.span ℂ (W.rectSpan x : Set C2)).topologicalClosure := by
  let M := (Submodule.span ℂ (W.rectSpan x : Set C2)).topologicalClosure
  have hc : IsClosed (M : Set C2) := isClosed_closure
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,v⟩,rfl⟩
  let L := W.rectLeft v
  have h : ⊤ ≤ (M.restrictScalars ℝ).comap L.toLinearMap := by
    rw [← x.dense_span]
    refine Submodule.topologicalClosure_minimal _ ?_ (hc.preimage L.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Submodule.span ℂ (W.rectSpan x : Set C2)).le_topologicalClosure
      (Submodule.subset_span (W.rect_mem x i v))
  exact h (show u ∈ (⊤ : Submodule ℝ Aᗮ) from trivial)

theorem rectangles_bound [CompleteSpace T] (f : C2) {R : ℝ} (hR : 0 < R)
    {z : C2} (hz : z ∈ W.rectangles A) :
    ‖⟪z,f⟫_ℂ‖ ≤ (2 * rectBound f R) * ‖z‖ := by
  obtain ⟨_,x,_⟩ := exists_hilbertBasis ℝ Aᗮ
  have hn : 0 ≤ rectBound f R := by
    unfold rectBound
    have := massOne_nonneg f
    positivity
  exact complex_tests (M := W.rectSpan x) (fun _ hu => W.rectSpan_real x hu) f hn
    (fun _ hu => W.rectSpan_test x x.orthonormal f hR hu) (W.rectangles_le A x hz)

theorem projection_from_tests (M : Submodule ℂ C2) [M.HasOrthogonalProjection]
    (f : C2) {c : ℝ} (hc : 0 ≤ c) (h : ∀ z ∈ M, ‖⟪z,f⟫_ℂ‖ ≤ c * ‖z‖) :
    ‖M.starProjection f‖ ≤ c := by
  let z := M.starProjection f
  have hz : z ∈ M := (M.orthogonalProjectionOnto f).property
  have he := M.inner_right_of_mem_orthogonal hz (Submodule.sub_starProjection_mem_orthogonal f)
  rw [inner_sub_right,sub_eq_zero] at he
  have hh := h z hz
  change ⟪z,f⟫_ℂ = ⟪z,z⟫_ℂ at he
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hh
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with h'|h'
  · exact h'.ge.trans hc
  · exact (mul_le_mul_iff_left₀ h').mp (by linarith)

theorem rectangles_projection [CompleteSpace T] (f : C2) {R : ℝ} (hR : 0 < R) :
    ‖(W.rectangles A).starProjection f‖ ≤ 2 * rectBound f R := by
  refine projection_from_tests _ f ?_ (fun _ hz => W.rectangles_bound A f hR hz)
  unfold rectBound
  have := massOne_nonneg f
  positivity

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Projection on the full first Gaussian order and decay of low-order tests. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T)
local notation "C2" => Lp ℂ 2 normalProduct

abbrev linearSpace := generated W.letter

def letterMap : T →ₗ[ℝ] C2 where
  toFun := W.letter
  map_add' := W.letter_add
  map_smul' := fun c x => W.letter_smul x c

def linearBound (f : C2) (R : ℝ) :=
  R * massOne f + R⁻¹ * (normalConstant * ‖f‖)

theorem linear_test (f : C2) {R : ℝ} (hR : 0 < R) (x : T) :
    ‖⟪W.letter x,f⟫_ℂ‖ ≤ linearBound f R * ‖W.letter x‖ := by
  by_cases hx : x = 0
  · have hh : W.letter x = 0 := norm_eq_zero.mp (by rw [norm_letter,hx,norm_zero])
    simp [hh]
  have hn := norm_pos_iff.mpr hx
  have he := test_fourth f (W.letter x) (mul_pos hR hn) (W.G_fourth x) (by
    filter_upwards [W.letter_ae x] with ω hh
    rw [hh,Complex.norm_real,Real.norm_eq_abs])
  refine he.trans_eq ?_
  rw [W.norm_letter,linearBound]
  field_simp

theorem linear_projection (f : C2) {R : ℝ} (hR : 0 < R) :
    ‖W.linearSpace.starProjection f‖ ≤ 2 * linearBound f R := by
  have hk : 0 ≤ linearBound f R := by
    unfold linearBound
    have := massOne_nonneg f
    have := normalConstant_nonneg
    positivity
  apply projection_from_tests _ _ (by positivity)
  have hr (u : C2) (hu : u ∈ LinearMap.range W.letterMap) :
      ∀ᵐ ω ∂normalProduct, (u ω).im = 0 := by
    obtain ⟨x,rfl⟩ := hu
    filter_upwards [W.letter_ae x] with ω hh
    change (W.letter x ω).im = 0
    rw [hh,Complex.ofReal_im]
  have hb (u : C2) (hu : u ∈ LinearMap.range W.letterMap) :
      ‖⟪u,f⟫_ℂ‖ ≤ linearBound f R * ‖u‖ := by
    obtain ⟨x,rfl⟩ := hu
    exact W.linear_test f hR x
  exact fun _ hz => complex_tests hr f hk hb hz

theorem low_decay {ι : Type*} {l : Filter ι} {f : ι → C2} {c D : ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hf : ∀ i, ‖f i‖ ≤ D)
    (h₁ : Tendsto (fun i => massOne (f i)) l (𝓝 0)) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i)
    (hb : ∀ i R, 0 < R → u i ≤ 2 * (R * massOne (f i) + R⁻¹ * (c * ‖f i‖))) :
    Tendsto u l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1 + 4*c*D/ε
  have hr : 0 < R := by unfold R; positivity
  have hs : R⁻¹ * (c*D) < ε/4 := by
    rw [inv_mul_lt_iff₀ hr]
    unfold R
    field_simp
    linarith
  have ht : Tendsto (fun i => R * massOne (f i)) l (𝓝 0) := by
    simpa using h₁.const_mul R
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < ε/4))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hu i)]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf i) hc)
    (inv_nonneg.mpr hr.le)
  change R * massOne (f i) < ε/4 at hi
  linarith [hb i R hr]

theorem vanishing_projections [CompleteSpace T] (A : Submodule ℝ T)
    {ι : Type*} {l : Filter ι} {f : ι → C2} {D : ℝ} (hD : 0 ≤ D) (hf : ∀ i, ‖f i‖ ≤ D)
    (h₁ : Tendsto (fun i => massOne (f i)) l (𝓝 0)) :
    Tendsto (fun i => ‖⟪vacuum,f i⟫_ℂ‖) l (𝓝 0) ∧
    Tendsto (fun i => ‖W.linearSpace.starProjection (f i)‖) l (𝓝 0) ∧
    Tendsto (fun i => ‖(W.rectangles A).starProjection (f i)‖) l (𝓝 0) := by
  refine ⟨squeeze_zero (fun i => norm_nonneg _) (fun i => vacuum_test _) h₁,?_,?_⟩
  · exact low_decay normalConstant_nonneg hD hf h₁ (fun i => norm_nonneg _)
      (fun i _ h => W.linear_projection (f i) h)
  · exact low_decay (by positivity : 0 ≤ 3*normalConstant^2) hD hf h₁ (fun i => norm_nonneg _)
      (fun i _ h => W.rectangles_projection A (f i) h)

end OperatorPhaseRetrieval.Three.WhiteNoise

end
