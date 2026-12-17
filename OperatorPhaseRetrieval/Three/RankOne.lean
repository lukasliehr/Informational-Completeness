import OperatorPhaseRetrieval.Three.Vanishing

/-! The quantitative obstruction on two copies is uniform over the varying
signals. Hence taking a second limit of the private coordinates is unnecessary. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace Construction
variable (C : Construction)

theorem loss_smul (i : Fin 3) (x y : C2) (a b : ℂ) :
    C.diagonalLoss i (a • x) (b • y) = (‖a‖ * ‖b‖) * C.diagonalLoss i x y := by
  simp only [diagonalLoss,C.Q_smul,C.N_smul,Model.u,map_smul,norm_smul]
  ring

theorem two_copy_bound (hr : C.ProductEstimate)
    {x y : C2} (hx : x ∈ meanZero) (hy : y ∈ meanZero) (h₁ : 0 < ‖x‖) (h₂ : 0 < ‖y‖) :
    ‖x‖ * ‖y‖ / 16 ≤ 5 * ∑ i, C.diagonalLoss i x y := by
  let a := (‖x‖ : ℂ)⁻¹
  let b := (‖y‖ : ℂ)⁻¹
  have ha : ‖a‖ * ‖x‖ = 1 := by
    rw [show a = (‖x‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos h₁,inv_mul_cancel₀ h₁.ne']
  have hb : ‖b‖ * ‖y‖ = 1 := by
    rw [show b = (‖y‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos h₂,inv_mul_cancel₀ h₂.ne']
  have hp : C.SeparationEstimate := fun _ _ h z hz => C.Q_pair h z hz
  have hh := C.diagonal_absorb hr hp (meanZero.smul_mem a hx) (meanZero.smul_mem b hy)
    ((norm_smul _ _).trans ha) ((norm_smul _ _).trans hb)
  simp only [C.loss_smul,← Finset.mul_sum] at hh
  have he : ‖x‖ * ‖y‖ * (‖a‖ * ‖b‖) = 1 := by
    rw [mul_mul_mul_comm,mul_comm _ ‖a‖,mul_comm _ ‖b‖,ha,hb,one_mul]
  have hw := mul_le_mul_of_nonneg_left hh (mul_nonneg h₁.le h₂.le)
  rw [mul_left_comm _ (5:ℝ),← mul_assoc (‖x‖*‖y‖),he,one_mul] at hw
  linarith

end Construction

theorem two_copy_of_product {C : Construction} (hr : C.ProductEstimate) {x y : PairStage → C2}
    (hx : ∀ z, x z ∈ meanZero) (hy : ∀ z, y z ∈ meanZero)
    (hxn : Tendsto (fun z => ‖x z‖) both (𝓝 1)) (hyn : Tendsto (fun z => ‖y z‖) both (𝓝 1))
    (he : ∀ i, ∃ e : PairStage → ℝ, Tendsto e both (𝓝 0) ∧ ∀ z,
      ‖C.Q i false (x z)‖ * ‖C.Q i false (y z)‖ ≤
        ‖C.N i false (x z)‖ * ‖C.N i false (y z)‖ +
        ‖C.M.u (i,false) (x z)‖ * ‖C.M.u (i,false) (y z)‖ + e z) : False := by
  choose e ht hb using he
  have h₀ : Tendsto (fun z => 5 * ∑ i, e i z) both (𝓝 0) := by
    simpa only [Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => ht i)).const_mul 5
  have hh : ∀ᶠ z in both, ‖x z‖ * ‖y z‖ / 16 ≤ 5 * ∑ i, e i z := by
    filter_upwards [hxn.eventually (lt_mem_nhds zero_lt_one),
      hyn.eventually (lt_mem_nhds zero_lt_one)] with z h₁ h₂
    refine (C.two_copy_bound hr (hx z) (hy z) h₁ h₂).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num))
    intro i _
    unfold Construction.diagonalLoss
    linarith [hb i z]
  have := le_of_tendsto_of_tendsto ((hxn.mul hyn).div_const 16) h₀ hh
  norm_num at this

end OperatorPhaseRetrieval.Three

end

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem two_copy_impossible {C : Construction} {x y : PairStage → C2}
    (hx : ∀ z, x z ∈ meanZero) (hy : ∀ z, y z ∈ meanZero)
    (hxn : Tendsto (fun z => ‖x z‖) both (𝓝 1)) (hyn : Tendsto (fun z => ‖y z‖) both (𝓝 1))
    (he : ∀ i, ∃ e : PairStage → ℝ, Tendsto e both (𝓝 0) ∧ ∀ z,
      ‖C.Q i false (x z)‖ * ‖C.Q i false (y z)‖ ≤
        ‖C.N i false (x z)‖ * ‖C.N i false (y z)‖ +
        ‖C.M.u (i,false) (x z)‖ * ‖C.M.u (i,false) (y z)‖ + e z) : False :=
  two_copy_of_product C.M.product_frame hx hy hxn hyn he

end OperatorPhaseRetrieval.Three

end

/-! Rotating the real pair preserves the windows and all angular defects.
After rotation only the second late column contributes to the tests. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {B : Batch C}

namespace ROne

def mix (a b : ℝ) (x y : C2) := (a:ℂ) • x + (b:ℂ) • y

theorem mix_sq (a b : ℝ) (x y : C2) :
    ‖mix a b x y‖^2 = a^2 * ‖x‖^2 + b^2 * ‖y‖^2 + 2 * a * b * (⟪x,y⟫_ℂ).re := by
  rw [mix,norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex,norm_smul,norm_smul,
    inner_smul_left,inner_smul_right]
  simp only [Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem mix_unit {a b : ℝ} (h : a^2+b^2=1) {x y : C2}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : (⟪x,y⟫_ℂ).re = 0) :
    ‖mix a b x y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [mix_sq,hx,hy,ho,mul_zero,add_zero,one_pow,mul_one] using h

theorem mix_energy {a b : ℝ} (h : a^2+b^2=1) (x y : C2) (t : ℝ) :
    C.energy (mix a b x y) (mix (-b) a x y) t = C.energy x y t := by
  let L := (C.M.W.past (clockCuts.cut t)).starProjection
  have he (u v : ℝ) : L (mix u v x y) = mix u v (L x) (L y) := by
    rw [mix,map_add,map_smul,map_smul]; rfl
  change ‖L (mix a b x y)‖^2 + ‖L (mix (-b) a x y)‖^2 = ‖L x‖^2 + ‖L y‖^2
  rw [he,he,mix_sq,mix_sq]
  linear_combination (‖L x‖^2 + ‖L y‖^2) * h

theorem mix_angle {a b : ℝ} (h : a^2+b^2=1) (x y : C2) :
    angular (mix a b x y) (mix (-b) a x y) = angular x y := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add ((a:ℂ) • x) ((b:ℂ) • y),
    Lp.coeFn_add (((-b:ℝ):ℂ) • x) ((a:ℂ) • y),Lp.coeFn_smul (a:ℂ) x,Lp.coeFn_smul (b:ℂ) y,
    Lp.coeFn_smul ((-b:ℝ):ℂ) x,Lp.coeFn_smul (a:ℂ) y] with t hx hy ha hb hc hd
  simp only [mix,hx,hy,Pi.add_apply,ha,hb,hc,hd,Pi.smul_apply,smul_eq_mul]
  congr 1
  simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  linear_combination ((x t).re * (y t).im - (x t).im * (y t).re) * h

theorem mix_piece (D : Window C) (a b : ℝ) (n : ℕ) :
    D.piece n (mix a b D.f D.g) = mix a b (D.X n) (D.Y n) := by
  let L := (C.M.W.past (clockCuts.cut (D.hi n))).starProjection -
    (C.M.W.past (clockCuts.cut (D.lo n))).starProjection
  change ((D.size n : ℂ)⁻¹) • L (mix a b D.f D.g) =
    mix a b (((D.size n : ℂ)⁻¹) • L D.f) (((D.size n : ℂ)⁻¹) • L D.g)
  rw [mix,mix,map_add,map_smul,map_smul,smul_add,smul_comm _ (a:ℂ),smul_comm _ (b:ℂ)]

theorem rotate (hB : B.Failing) (hf : ∀ k, ‖(B.D k).f‖ = 1) (hg : ∀ k, ‖(B.D k).g‖ = 1)
    (ho : ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0)
    (a b : ℝ) (hne : a^2+b^2=1)
    (hz : Tendsto (fun z => ‖mix a b (B.x z) (B.y z)‖) high (𝓝 0)) :
    ∃ D : Batch C, D.Failing ∧ (∀ k, ‖(D.D k).f‖ = 1) ∧ Tendsto (fun z => ‖D.x z‖) high (𝓝 0) := by
  have hne' : (-b)^2+a^2=1 := by linarith
  let E (k : ℕ) : Window C :=
    { B.D k with
      f := mix a b (B.D k).f (B.D k).g
      g := mix (-b) a (B.D k).f (B.D k).g
      first := (mix_unit hne (hf k) (hg k) (ho k)).le
      second := (mix_unit hne' (hf k) (hg k) (ho k)).le
      remain := by
        intro n
        rw [mix_energy hne,mix_energy hne]
        exact (B.D k).remain n }
  refine ⟨⟨E,B.scale,B.positive,B.uniform⟩,?_,fun k => mix_unit hne (hf k) (hg k) (ho k),?_⟩
  · intro k i
    change angular (C.U i (mix a b (B.D k).f (B.D k).g))
      (C.U i (mix (-b) a (B.D k).f (B.D k).g)) < _
    have he (p q : ℝ) (x y : C2) : C.U i (mix p q x y) = mix p q (C.U i x) (C.U i y) := by
      rw [mix,map_add,map_smul,map_smul]; rfl
    rw [he,he,mix_angle hne]
    exact hB k i
  · exact hz.congr' (Eventually.of_forall fun z => congrArg norm
      (mix_piece (B.D z.2) a b z.1).symm)

theorem y_full (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0)) :
    Tendsto (fun z => ‖B.y z‖) high (𝓝 1) := by
  have ht := ((hz.pow 2).const_sub 1).sqrt
  norm_num at ht
  apply ht.congr'
  exact Eventually.of_forall fun z => by
    have he : ‖B.x z‖^2 + ‖B.y z‖^2 = 1 := (B.D z.2).norm_pair _
    dsimp only
    rw [show 1 - ‖B.x z‖^2 = ‖B.y z‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]

theorem quiet (hB : B.Failing) (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0)) :
    B.Quiet B.f (fun _ => 0) (fun _ => 0) B.y := by
  intro i h ψ K hk hK hp
  have hs : Tendsto (fun z => (⟪(ψ z).act (C.pre i (B.lo z) (B.g z)),
      C.probe i (h z).x (B.x z)⟫_ℂ).im) high (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht := hz.const_mul K
    rw [mul_zero] at ht
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
    filter_upwards [hK] with z hψ
    rw [Real.dist_eq,sub_zero]
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul ?_ ?_ (norm_nonneg _) hk))
    · exact ((ψ z).act_bound _).trans ((mul_le_of_le_one_right (ψ z).level_nonneg
        ((C.pre_bound i _ _).trans (B.D z.2).second)).trans hψ)
    · simpa only [(h z).unit,one_mul] using C.probe_bound i (h z).x (B.x z)
  have ht := (B.quiet hB i h ψ K hk hK hp).add hs
  rw [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun z => by
    simp only [observes,moment,C.probe_zero,inner_zero_right,sub_zero,Complex.sub_im,
      sub_add_cancel]

end ROne
end OperatorPhaseRetrieval.Three

end

/-! When a positive amount of energy of the first signal lies after time zero,
its single-column windows supply the earlier copy for the trace bound. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {B : Batch C}

namespace ROne

def remaining (B : Batch C) (z : Stage) := ‖B.f z - C.M.part 0 (B.f z)‖

theorem single_energy (C : Construction) (x : C2) {s : ℝ} (hs : s ≤ 1) :
    C.energy x 0 1 - C.energy x 0 s = ‖x - C.M.part s x‖^2 := by
  rw [← C.gap_end,Construction.energy,Construction.energy,energy_diff x 0 hs]
  simp [Construction.gap,WhiteNoise.increment,pastPart]

theorem single_batch {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ z : Stage in high, r ≤ (remaining B z)^2) :
    ∃ D : Batch C, (∀ k, (D.D k).g = 0) ∧ ∀ᶠ z in high, D.f z = B.f z := by
  have he (k : ℕ) (hk : r ≤ ‖(B.D k).f - C.M.part 0 (B.D k).f‖^2) :
      ∃ D : Window C, D.f = (B.D k).f ∧ D.g = 0 ∧ D.r = r :=
    Window.make (B.D k).first (by simp) hr (by rw [single_energy C _ zero_le_one]; exact hk)
  obtain ⟨z,hz⟩ := h.exists
  obtain ⟨d,_,hd,hd'⟩ := he z.2 hz
  have ha (k : ℕ) : ∃ D : Window C, D.g = 0 ∧ D.r = r ∧
      (r ≤ ‖(B.D k).f - C.M.part 0 (B.D k).f‖^2 → D.f = (B.D k).f) := by
    by_cases hk : r ≤ ‖(B.D k).f - C.M.part 0 (B.D k).f‖^2
    · obtain ⟨D,h₁,h₂,h₃⟩ := he k hk
      exact ⟨D,h₂,h₃,fun _ => h₁⟩
    · exact ⟨d,hd,hd',fun he => (hk he).elim⟩
  choose D hD using ha
  exact ⟨⟨D,r,hr,fun k => (hD k).2.1⟩,fun k => (hD k).1,
    h.mono fun z hz => (hD z.2).2.2 hz⟩

theorem single_compare {D : Batch C} (hB : B.Failing)
    (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0))
    (hD : ∀ k, (D.D k).g = 0) (he : ∀ᶠ z in high, D.f z = B.f z) :
    Batch.Comparison B D (fun _ => 0) B.y := by
  refine ⟨fun _ => by simp,fun z => (B.D z.2).norm_Y z.1,?_,?_⟩
  · intro n
    have hu := (B.tail_limit.1.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0)] at hu
    filter_upwards [he,hu.eventually (gt_mem_nhds
      (show 0 < D.scale * (1/2:ℝ)^(n+1) from mul_pos D.positive (by positivity)))]
        with z hz ht
    change ‖B.f z - C.M.part (B.lo z) (B.f z)‖^2 < D.scale * (1/2:ℝ)^(n+1) at ht
    rw [← single_energy C _ ((B.D z.2).interval z.1).2] at ht
    have hh := (D.D z.2).remain (n+1)
    rw [D.uniform,hD] at hh
    change C.energy (D.f z) 0 1 - C.energy (D.f z) 0 ((D.D z.2).hi n) = _ at hh
    rw [hz] at hh
    by_contra! h
    have hm : C.energy (B.f z) 0 (B.lo z) ≤ C.energy (B.f z) 0 ((D.D z.2).hi n) :=
      C.M.W.energy_mono clockCuts _ _ h.le
    linarith
  · intro i h ψ K hk hK hp
    apply (quiet hB hz i h ψ K hk hK hp).congr'
    filter_upwards [he] with z hf
    dsimp only [Batch.g]
    rw [hf,hD]

theorem single_y {D : Batch C} (hD : ∀ k, (D.D k).g = 0) (z : Stage) : D.y z = 0 := by
  simp [Batch.y,Window.Y,hD,Window.piece,Construction.gap,WhiteNoise.increment,pastPart]

theorem single_x {D : Batch C} (hD : ∀ k, (D.D k).g = 0) (z : Stage) : ‖D.x z‖ = 1 := by
  have he : ‖D.x z‖^2 + ‖D.y z‖^2 = 1 := (D.D z.2).norm_pair _
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [single_y hD,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,one_pow] using he

theorem cross {D : Batch C} (hD : ∀ k, (D.D k).g = 0)
    (H : Batch.Comparison B D (fun _ => 0) B.y) (i : Fin 3) :
    ∃ e : PairStage → ℝ, Tendsto e both (𝓝 0) ∧ ∀ z,
      ‖C.Q i false (D.x (earlyIndex z))‖ * ‖C.Q i false (B.y z.2)‖ ≤
      ‖C.N i false (D.x (earlyIndex z))‖ * ‖C.N i false (B.y z.2)‖ +
      ‖C.M.u (i,false) (D.x (earlyIndex z))‖ * ‖C.M.u (i,false) (B.y z.2)‖ + e z := by
  have hl : Local B (fun _ => 0) := by
    intro z
    simp [Construction.gap,WhiteNoise.increment,pastPart]
  obtain ⟨e,he,h⟩ := H.trace hl B.localY i false
  refine ⟨e,he,fun z => ?_⟩
  simpa only [single_y hD,Construction.competitor,C.Q_zero,C.N_zero,Model.u,map_zero,
    dual_outer] using h z

end ROne
end OperatorPhaseRetrieval.Three

end

/-! If the first signal tends to its scalar component, the two real
quadratures compare the positive and negative active projections. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {B : Batch C}

namespace ROne

def scalar (B : Batch C) (z : Stage) : ℂ := ⟪vacuum,B.f z⟫_ℂ

theorem scalar_norm (hf : ∀ k, ‖(B.D k).f‖ = 1)
    (hs : Tendsto (remaining B) high (𝓝 0)) :
    Tendsto (fun z => ‖scalar B z‖) high (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hs
  intro z
  have he : C.M.part 0 (B.f z) = scalar B z • vacuum := C.M.I.past_zero _
  have hh := abs_norm_sub_norm_le (B.f z) (C.M.part 0 (B.f z))
  change |‖B.f z‖ - ‖C.M.part 0 (B.f z)‖| ≤ remaining B z at hh
  have hm : ‖C.M.part 0 (B.f z)‖ = ‖scalar B z‖ := by
    rw [he,norm_smul,norm_vacuum,mul_one]
  rw [hm,show ‖B.f z‖ = 1 from hf _] at hh
  rwa [Real.dist_eq,abs_sub_comm]

theorem scalar_pre (hs : Tendsto (remaining B) high (𝓝 0)) (i : Fin 3) :
    Tendsto (fun z => ‖C.pre i (B.lo z) (B.f z) - scalar B z • vacuum‖) high (𝓝 0) := by
  have ht := B.tail_limit.1.add hs
  rw [add_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  have he : C.pre i 0 (B.f z) = scalar B z • vacuum :=
    (C.M.I.past_zero _).trans (C.scalar_fixed i _)
  rw [← he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C.U i (B.f z)) _).trans_eq ?_
  rw [norm_sub_rev,C.pre_diff,C.pre_diff]
  rfl

theorem scalar_tests (hB : B.Failing) (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0))
    (hs : Tendsto (remaining B) high (𝓝 0)) (i : Fin 3)
    (h : ∀ z, UnitField (B.lo z) (B.hi z)) :
    Tendsto (fun z => (⟪scalar B z • vacuum,C.probe i (h z).x (B.y z)⟫_ℂ).im)
      high (𝓝 0) := by
  have ht := quiet hB hz i h (fun _ => Test.one) 1 zero_le_one
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => Test.one_based C _)
  simp only [observes,moment,Test.one_act,C.probe_zero,inner_zero_right,sub_zero] at ht
  have hu : Tendsto (fun z => (⟪C.pre i (B.lo z) (B.f z) - scalar B z • vacuum,
      C.probe i (h z).x (B.y z)⟫_ℂ).im) high (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (scalar_pre hs i)
    intro z
    rw [Real.dist_eq,sub_zero]
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_))
    have hb := C.probe_bound i (h z).x (B.y z)
    rw [(h z).unit,one_mul] at hb
    exact hb.trans ((B.D z.2).norm_Y z.1)
  simpa only [inner_sub_left,Complex.sub_im,sub_sub_cancel,sub_zero] using ht.sub hu

def response (B : Batch C) (i : Fin 3) (z : Stage) (v : C2) : ℂ :=
  conj (scalar B z) * ⟪v,C.Q i false (B.y z) + C.N i false (B.y z)⟫_ℂ

theorem scalar_channel (hB : B.Failing) (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0))
    (hs : Tendsto (remaining B) high (𝓝 0)) (i : Fin 3) (k : Bool)
    {u : Stage → Signal} (hu : UnitBound u) :
    Tendsto (fun z =>
      (response B i z (C.M.W.letter (C.M.L.active (false,k) (u z)))).im) high (𝓝 0) := by
  choose v r hr hr' he using fun z : Stage => (B.D z.2).direction z.1 (u z)
  apply scalar_tendsto_zero 1 (scalar_tests hB hz hs i (fun z => (v z).active C (false,k)))
  intro z
  have ha : C.probe i (C.M.L.active (false,k) (u z)) (B.y z) =
      (r z:ℂ) • C.probe i ((v z).active C (false,k)).x (B.y z) := by
    rw [C.probe_local _ _ (B.localY z),C.active_local,he z]
    unfold LabelSystem.active
    rw [map_smul,C.probe_scale]
    rfl
  have hf : response B i z (C.M.W.letter (C.M.L.active (false,k) (u z))) =
      ⟪scalar B z • vacuum,C.probe i (C.M.L.active (false,k) (u z)) (B.y z)⟫_ℂ := by
    rw [C.active_formula,inner_smul_left,inner_add_right,C.mean_contract,inner_smul_right,
      vacuum_inner,mul_one,add_zero]
    rfl
  rw [hf,ha,inner_smul_right,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,abs_mul,abs_of_nonneg (hr z)]
  exact mul_le_mul_of_nonneg_right ((hr' z).trans (hu z)) (abs_nonneg _)

theorem scalar_axis (hB : B.Failing) (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0))
    (hs : Tendsto (remaining B) high (𝓝 0)) (i : Fin 3)
    {a b : Stage → Signal} (ha : UnitBound a) (hb : UnitBound b) :
    Tendsto (fun z => (response B i z (C.M.axis false (a z) (b z))).im) high (𝓝 0) := by
  have ht := (scalar_channel hB hz hs i false ha).add (scalar_channel hB hz hs i true hb)
  simpa only [response,C.M.axis_add,inner_add_left,mul_add,Complex.add_im,zero_add] using ht

theorem response_bar (B : Batch C) (i : Fin 3) (z : Stage) (x y : C2)
    (hx : bar x = x) (hy : bar y = y) :
    response B i z (x + Complex.I • y) - conj (response B i z (bar (x + Complex.I • y))) =
      2 * Complex.I * ((response B i z x).im:ℂ) + 2 * ((response B i z y).im:ℂ) := by
  have algebra (c a b : ℂ) :
      c * (a + -Complex.I*b) - conj (c * (a + Complex.I*b)) =
        2 * Complex.I * ((c*a).im:ℂ) + 2 * ((c*b).im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  rw [map_add,bar_smul,hx,hy]
  simp only [response,inner_add_left,inner_smul_left,Complex.conj_I,map_neg,neg_neg]
  exact algebra _ _ _

def defect (B : Batch C) (i : Fin 3) (z : Stage) : ℝ :=
  ‖response B i z (C.Q i false (B.y z)) - conj (response B i z (bar (C.Q i false (B.y z))))‖

theorem defect_zero (hB : B.Failing) (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0))
    (hs : Tendsto (remaining B) high (𝓝 0)) (i : Fin 3) :
    Tendsto (defect B i) high (𝓝 0) := by
  obtain ⟨p,q,s,t,he,hp,hq,hs',ht⟩ := uniform_quadratures
    (fun z => C.Q i false (B.y z)) (M := C.M) (r := false)
    (fun z => C.M.plus_mem _ _) (fun z => (C.Q_norm _ _ _).trans ((B.D z.2).norm_Y z.1))
  have hL := (complex_zero (scalar_axis hB hz hs i hp hq)).const_mul (2 * Complex.I)
  have hR := (complex_zero (scalar_axis hB hz hs i hs' ht)).const_mul 2
  have hh := (hL.add hR).norm
  simp only [mul_zero,add_zero,norm_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun z => by
    dsimp only [defect]
    rw [he z,response_bar B i z _ _ (C.M.axis_bar false _ _) (C.M.axis_bar false _ _)]

end ROne
end OperatorPhaseRetrieval.Three

end

/-! The three settings exclude a scalar first signal. Thus a real rank-one
limit would give two separated copies obeying the product bound. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {B : Batch C}

namespace ROne

theorem sign_balance (B : Batch C) (i : Fin 3) (z : Stage) :
    ‖scalar B z‖ * (‖C.Q i false (B.y z)‖^2 - ‖C.N i false (B.y z)‖^2) ≤
      2 * defect B i z := by
  let q := C.Q i false (B.y z)
  let n := C.N i false (B.y z)
  have hp : q ∈ C.M.positive false := C.M.plus_mem _ _
  have hn : n ∈ C.M.negative false := C.M.minus_mem _ _
  have ha : ‖response B i z q‖ = ‖scalar B z‖ * ‖q‖^2 := by
    change ‖conj (scalar B z) * ⟪q,q+n⟫_ℂ‖ = _
    rw [inner_add_right,C.M.pos_neg _ hp hn,add_zero,inner_self_eq_norm_sq_to_K,
      norm_mul,RCLike.norm_conj,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  have hb : ‖conj (response B i z (bar q))‖ ≤ ‖scalar B z‖ * (‖q‖ * ‖n‖) := by
    have ho := inner_eq_zero_symm.mp (C.M.pos_neg _ hp (C.M.bar_pos _ hp))
    change ‖conj (conj (scalar B z) * ⟪bar q,q+n⟫_ℂ)‖ ≤ _
    rw [inner_add_right,ho,zero_add,RCLike.norm_conj,norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq
      (by rw [bar_norm])) (norm_nonneg _)
  have hd : ‖response B i z q‖ - ‖conj (response B i z (bar q))‖ ≤ defect B i z :=
    norm_sub_norm_le _ _
  change ‖scalar B z‖ * (‖q‖^2 - ‖n‖^2) ≤ _
  linarith only [ha,hb,hd,mul_nonneg (norm_nonneg (scalar B z)) (sq_nonneg (‖q‖ - ‖n‖))]

theorem sign_lower (C : Construction) (x : C2) (hx : x ∈ meanZero) :
    ‖x‖^2/8 ≤ 2 * ∑ i, (‖C.Q i false x‖^2 - ‖C.N i false x‖^2) := by
  have he (i : Fin 3) : ‖C.privatePart (i+1) x‖^2 + ‖C.privatePart (i+2) x‖^2 ≤
      ‖C.Q i false x‖^2 := by
    rw [C.Q_false_sq]
    linarith [sq_nonneg ‖C.rot i x‖]
  have h (i : Fin 3) : ‖C.N i false x‖^2 ≤ ‖C.privatePart i x‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (C.N_le i false x) 2
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  norm_num [show (1:Fin 3)+2 = 0 by decide,show (2:Fin 3)+1 = 0 by decide,
    show (2:Fin 3)+2 = 1 by decide,show (1:Fin 3)+1 = 2 by decide] at h₀ h₁ h₂
  rw [Fin.sum_univ_three]
  linarith only [h₀,h₁,h₂,h 0,h 1,h 2,C.Q_pair (by decide : (0:Fin 3) ≠ 1) x hx,
    sq_nonneg ‖C.Q 2 false x‖]

theorem scalar_bound (B : Batch C) (z : Stage) :
    ‖scalar B z‖ * (‖B.y z‖^2/8) ≤ 4 * ∑ i, defect B i z := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sign_balance B i z)
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left (sign_lower C _ (B.y_centered z))
    (norm_nonneg (scalar B z))]

theorem scalar_impossible (hB : B.Failing) (hf : ∀ k, ‖(B.D k).f‖ = 1)
    (hz : Tendsto (fun z => ‖B.x z‖) high (𝓝 0)) (hs : Tendsto (remaining B) high (𝓝 0)) :
    False := by
  have hl := (scalar_norm hf hs).mul (((y_full hz).pow 2).div_const 8)
  have hr := (tendsto_finsetSum Finset.univ (fun i _ => defect_zero hB hz hs i)).const_mul 4
  have hh := le_of_tendsto_of_tendsto' hl hr (scalar_bound B)
  norm_num at hh

theorem two_copies (hB : B.Failing) (hf : ∀ k, ‖(B.D k).f‖ = 1) (hg : ∀ k, ‖(B.D k).g‖ = 1)
    (ho : ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0)
    (a b : ℝ) (hne : a^2+b^2=1)
    (hz : Tendsto (fun z => ‖(a:ℂ) • B.x z + (b:ℂ) • B.y z‖) high (𝓝 0)) :
    ∃ x y : PairStage → C2, (∀ z, x z ∈ meanZero) ∧ (∀ z, y z ∈ meanZero) ∧
      Tendsto (fun z => ‖x z‖) both (𝓝 1) ∧ Tendsto (fun z => ‖y z‖) both (𝓝 1) ∧
      ∀ i, ∃ e : PairStage → ℝ, Tendsto e both (𝓝 0) ∧ ∀ z,
        ‖C.Q i false (x z)‖ * ‖C.Q i false (y z)‖ ≤
        ‖C.N i false (x z)‖ * ‖C.N i false (y z)‖ +
        ‖C.M.u (i,false) (x z)‖ * ‖C.M.u (i,false) (y z)‖ + e z := by
  obtain ⟨A,hA,hf',hz'⟩ := rotate hB hf hg ho a b hne hz
  have hbound (z : Stage) : 0 ≤ remaining A z ∧ remaining A z ≤ 1 :=
    ⟨norm_nonneg _, (C.M.W.past_error _ _).trans (A.D z.2).first⟩
  obtain ⟨t,ht,hs⟩ := real_limit (u := high) (f := remaining A) (Eventually.of_forall hbound)
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    exact (scalar_impossible hA hf' hz' hs).elim
  have hu : ∀ᶠ z : Stage in high, t^2/2 ≤ (remaining A z)^2 :=
    ((hs.pow 2).eventually (lt_mem_nhds (half_lt_self (pow_pos hp 2)))).mono
      fun _ hh => le_of_lt hh
  obtain ⟨D,hD,he⟩ := single_batch (by positivity) hu
  have H := single_compare hA hz' hD he
  refine ⟨fun z => D.x (earlyIndex z),fun z => A.y z.2,fun _ => D.x_centered _,
    fun _ => A.y_centered _,?_,(y_full hz').comp late_tendsto,cross hD H⟩
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun z => (single_x hD _).symm)

end ROne
end OperatorPhaseRetrieval.Three

end

/-! No real linear combination of unit coefficients can vanish
asymptotically on a failing sequence of normalized shell pairs. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Filter Topology
open scoped InnerProductSpace

theorem rank_one_impossible {C : Construction} {B : Batch C} (hB : B.Failing)
    (hf : ∀ k, ‖(B.D k).f‖ = 1) (hg : ∀ k, ‖(B.D k).g‖ = 1)
    (ho : ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0)
    (a b : ℝ) (hne : a^2+b^2=1)
    (hz : Tendsto (fun z => ‖(a:ℂ) • B.x z + (b:ℂ) • B.y z‖) high (𝓝 0)) : False := by
  obtain ⟨x,y,hx,hy,hxn,hyn,he⟩ := ROne.two_copies hB hf hg ho a b hne hz
  exact two_copy_impossible (C := C) hx hy hxn hyn he

end OperatorPhaseRetrieval.Three

end
