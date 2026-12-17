import OperatorPhaseRetrieval.Formulations
import OperatorPhaseRetrieval.StabilityReduction
import OperatorPhaseRetrieval.Three.Gaussian

/-! The exact angular criterion used in the ordered Gaussian construction.
Only real orthogonality is needed in the hypothesis. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace OperatorPhaseRetrieval.Three

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def angular (f g : L2 μ) : ℝ :=
  ∫ t, |(star (f t) * g t).im| ∂μ

def AngularGap (V : Fin 3 → H ≃ₗᵢ[ℂ] L2 μ) (κ : ℝ) : Prop :=
  ∀ f g : H, ‖f‖ = 1 → ‖g‖ = 1 → (⟪f, g⟫_ℂ).re = 0 →
    ∃ j, κ ≤ angular (V j f) (V j g)

theorem scalar_mix (z w : ℂ) :
    (star (z+w) * (Complex.I * (z-w))).im = ‖z‖^2 - ‖w‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem angular_mix (f g : L2 μ) :
    angular (f+g) (Complex.I • (f-g)) = ∫ t, |‖f t‖^2 - ‖g t‖^2| ∂μ := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_smul Complex.I (f-g), Lp.coeFn_sub f g]
    with t ha hs hd
  simp only [ha, hs, hd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, scalar_mix]

theorem mag_norm (f : L2 μ) : ‖magnitude f‖ = ‖f‖ := by
  have he : ∀ᵐ t ∂μ, ‖magnitude f t‖ = ‖f t‖ := by
    filter_upwards [magnitude_coeFn f] with t ht
    simp [ht]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem angular_le_gap (f g : L2 μ) :
    angular (f+g) (Complex.I • (f-g)) ≤
      ‖magnitude f - magnitude g‖ * (‖f‖ + ‖g‖) := by
  let d := magnitude f - magnitude g
  let s := magnitude f + magnitude g
  let a := (Lp.memLp d).norm.toLp _
  have ha : (a : X → ℝ) =ᵐ[μ] fun t => ‖d t‖ := MemLp.coeFn_toLp _
  have hnorm : ‖a‖ ≤ ‖d‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ha] with t ht
    simp [ht]
  rw [angular_mix]
  have hid : (∫ t, |‖f t‖^2 - ‖g t‖^2| ∂μ) = ⟪a, s⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, Lp.coeFn_add (magnitude f) (magnitude g),
      Lp.coeFn_sub (magnitude f) (magnitude g), magnitude_coeFn f, magnitude_coeFn g]
      with t ht hp hm hf hg
    change |‖f t‖^2 - ‖g t‖^2| = ⟪a t, (magnitude f + magnitude g) t⟫_ℝ
    rw [Real.inner_apply, ht]
    unfold d
    rw [hm, hp, Pi.sub_apply, Pi.add_apply, hf, hg, Real.norm_eq_abs,
      sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    ring
  rw [hid]
  refine ((le_abs_self _).trans (show |⟪a, s⟫_ℝ| ≤ ‖a‖ * ‖s‖ by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) a s)).trans (mul_le_mul hnorm ?_ (norm_nonneg _) (norm_nonneg _))
  simpa only [mag_norm] using norm_add_le (magnitude f) (magnitude g)

theorem mix_unit (u v : H) (ho : ⟪u,v⟫_ℂ = 0) (hn : ‖u‖^2 + ‖v‖^2 = 1) :
    ‖u+v‖ = 1 ∧ ‖Complex.I • (u-v)‖ = 1 ∧
    (⟪u+v,Complex.I • (u-v)⟫_ℂ).re = 0 := by
  have ho' : ⟪v,u⟫_ℂ = 0 := by rw [← inner_conj_symm, ho]; simp
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_add_sq (𝕜 := ℂ) u v
    rw [ho, map_zero] at h
    nlinarith [norm_nonneg (u+v)]
  · have h := norm_sub_sq (𝕜 := ℂ) u v
    rw [ho, map_zero] at h
    rw [norm_smul, Complex.norm_I, one_mul]
    nlinarith [norm_nonneg (u-v)]
  · simp [inner_smul_right, inner_sub_right, inner_add_left, ho, ho',
      inner_self_eq_norm_sq_to_K, pow_two]

theorem stable_of_angular (V : Fin 3 → H ≃ₗᵢ[ℂ] L2 μ) {κ : ℝ} (hV : AngularGap V κ) :
    StableUnitaryFamily (κ/2) (fun j => (V 0).symm.trans (V j)) := by
  apply stableUnitaryFamily_of_normalized_orthogonal
  intro u v huv hn
  obtain ⟨h₁,h₂,h₃⟩ := mix_unit u v huv hn
  obtain ⟨j,hj⟩ := hV ((V 0).symm (u+v)) ((V 0).symm (Complex.I • (u-v)))
    (by rw [LinearIsometryEquiv.norm_map, h₁]) (by rw [LinearIsometryEquiv.norm_map, h₂])
    (by rw [LinearIsometryEquiv.inner_map_map, h₃])
  let W := (V 0).symm.trans (V j)
  change κ ≤ angular (W (u+v)) (W (Complex.I • (u-v))) at hj
  rw [map_add, map_smul, map_sub] at hj
  have hm := hj.trans (angular_le_gap (W u) (W v))
  rw [W.norm_map, W.norm_map] at hm
  have hs : ‖u‖ + ‖v‖ ≤ 2 := by nlinarith [sq_nonneg (‖u‖-‖v‖)]
  have he := hm.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  refine le_trans ?_ (norm_le_pi_norm
    (fun k => magnitude (((V 0).symm.trans (V k)) u) -
      magnitude (((V 0).symm.trans (V k)) v)) j)
  change κ/2 ≤ ‖magnitude (W u) - magnitude (W v)‖
  linarith

end OperatorPhaseRetrieval.Three

end

/-! Transport of the three-setting estimate, including the zero space. -/

noncomputable section

open MeasureTheory TopologicalSpace

namespace OperatorPhaseRetrieval.Three

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The target in the terms of the public showcase. -/
def Goal (μ : Measure X) : Prop :=
  ∃ U : Fin 3 → L2 μ →L[ℂ] L2 μ, (∀ j, Isometry (U j) ∧ Function.Surjective (U j)) ∧
    U 0 = 1 ∧ ∃ C > 0, ∀ ψ φ : L2 μ, ⨅ θ : ℝ, ‖ψ - Complex.exp (θ * Complex.I) • φ‖ ≤
      C * ⨆ j, ‖modulusLp (U j ψ) - modulusLp (U j φ)‖

theorem goal_of_stable {c : ℝ} (hc : 0 < c)
    {V : Fin 3 → L2 μ ≃ₗᵢ[ℂ] L2 μ} (h : StableUnitaryFamily c V) : Goal μ := by
  let W := normalizeUnitaryFamily V 0
  refine ⟨fun j => (W j).toContinuousLinearEquiv.toContinuousLinearMap,
    fun j => ⟨(W j).isometry, (W j).surjective⟩, ?_, c⁻¹, inv_pos.mpr hc, fun ψ φ => ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change W 0 x = x
    exact (V 0).apply_symm_apply x
  · have hn := stableUnitaryFamily_normalize h 0 ψ φ
    change c * phaseDistance ψ φ ≤ measurementDistance W ψ φ at hn
    rw [phaseDistance_eq_iInf, measurementDistance_eq_iSup] at hn
    simp only [magnitude_eq_modulusLp] at hn
    exact (le_inv_mul_iff₀ hc).mpr hn

theorem goal_of_model (V : Fin 3 → H ≃ₗᵢ[ℂ] L2 ν) {κ : ℝ}
    (hk : 0 < κ) (hv : AngularGap V κ)
    [StandardBorelSpace Ω] [SigmaFinite ν] [NeZero ν] [NullSingletonClass ν]
    (μ : Measure X) [SeparableSpace (L2 μ)] (hμ : AtomlessMeasure μ) :
    Goal μ := by
  rcases subsingleton_or_nontrivial (L2 μ) with hzero | hne
  · let : Subsingleton (L2 μ) := hzero
    apply goal_of_stable (V := fun _ => LinearIsometryEquiv.refl ℂ (L2 μ)) zero_lt_one
    intro f g
    have hd := (phaseDistance_eq_zero_iff f g).mpr
      ⟨1, norm_one, Subsingleton.elim _ _⟩
    rw [hd, mul_zero]
    exact measurementDistance_nonneg _ _ _
  · let : Nontrivial (L2 μ) := hne
    obtain ⟨A,hA⟩ := exists_spatial_unitary ν (volume : Measure ℝ)
    obtain ⟨B,hB⟩ := exists_separable_atomless_spatial_unitary μ hμ
    exact goal_of_stable (half_pos hk)
      (stableUnitaryFamily_transport B hB
        (stableUnitaryFamily_transport A hA (stable_of_angular V hv)))

end OperatorPhaseRetrieval.Three

end

/-! A bounded real multiplier tests the imaginary part. The late interval estimate
follows by expanding the tail inside this one pairing. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure Test (μ : Measure X) where
  val : X → ℝ
  level : ℝ
  level_nonneg : 0 ≤ level
  meas : Measurable val
  bound : ∀ᵐ x ∂μ, |val x| ≤ level

namespace Test
variable (a : Test μ)

def act (f : L2 μ) : L2 μ :=
  let z : X → ℂ := fun x => (a.val x : ℂ) * f x
  have hm : AEStronglyMeasurable z μ :=
    a.meas.complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have he : ∀ᵐ x ∂μ, ‖z x‖ ≤ a.level * ‖f x‖ := by
    filter_upwards [a.bound] with x hx
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  ((Lp.memLp f).of_le_mul hm he).toLp _

theorem act_ae (f : L2 μ) :
    (a.act f : X → ℂ) =ᵐ[μ] fun x => (a.val x : ℂ) * f x := by
  unfold act
  exact MemLp.coeFn_toLp _

theorem act_bound (f : L2 μ) : ‖a.act f‖ ≤ a.level * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [a.bound, a.act_ae f] with x hx he
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem act_sub (f g : L2 μ) : a.act (f-g) = a.act f - a.act g := by
  apply Lp.ext
  filter_upwards [a.act_ae f,a.act_ae g,a.act_ae (f-g),Lp.coeFn_sub f g,
    Lp.coeFn_sub (a.act f) (a.act g)] with x hf hg hs hd he
  rw [he,Pi.sub_apply,hf,hg,hs,hd,Pi.sub_apply,mul_sub]

theorem symmetric (f g : L2 μ) : ⟪a.act f,g⟫_ℂ = ⟪f,a.act g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.act_ae f,a.act_ae g] with x hf hg
  simp [hf,hg,RCLike.inner_apply]
  ring

theorem angular_bound (f g : L2 μ) :
    |(⟪a.act f,g⟫_ℂ).im| ≤ a.level * angular f g := by
  rw [MeasureTheory.L2.inner_def,← RCLike.im_to_complex,
    ← integral_im (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _), angular,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _).im.abs ?_ ?_)
  · have hh := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f g).im.abs
    simp only [RCLike.im_to_complex,RCLike.inner_apply,mul_comm,Complex.star_def] at hh ⊢
    exact hh.const_mul _
  · filter_upwards [a.act_ae f,a.bound] with x hf hx
    change |(⟪a.act f x,g x⟫_ℂ).im| ≤ _
    have he : ⟪a.act f x,g x⟫_ℂ = (a.val x:ℂ) * (star (f x) * g x) := by
      simp [hf,RCLike.inner_apply]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem late (f g u v : L2 μ) (ho : ⟪a.act u,v⟫_ℂ = 0) :
    |(⟪a.act u,g⟫_ℂ - ⟪a.act v,f⟫_ℂ).im| ≤ a.level * (angular f g + ‖f-u‖ * ‖g-v‖) := by
  have he : (⟪a.act u,g⟫_ℂ - ⟪a.act v,f⟫_ℂ).im =
      (⟪a.act f,g⟫_ℂ).im - (⟪a.act (f-u),g-v⟫_ℂ).im := by
    rw [a.act_sub,inner_sub_left,inner_sub_right,inner_sub_right,ho,a.symmetric f v,
      ← inner_conj_symm (𝕜 := ℂ) (a.act v) f]
    simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im]
    ring
  rw [he,mul_add,← mul_assoc]
  refine (abs_sub _ _).trans (add_le_add (a.angular_bound _ _) ?_)
  exact ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans
    (mul_le_mul_of_nonneg_right (a.act_bound _) (norm_nonneg _))

end Test
end OperatorPhaseRetrieval.Three

end

/-! A failure sequence and the lower bound on its energy outside one complex direction. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Failure (V : Fin 3 → H ≃ₗᵢ[ℂ] L2 μ) : Prop :=
  ∃ f g : ℕ → H, ∀ n : ℕ, ‖f n‖ = 1 ∧ ‖g n‖ = 1 ∧ (⟪f n,g n⟫_ℂ).re = 0 ∧
    ∀ j, angular (V j (f n)) (V j (g n)) < 1 / ((n:ℝ)+4)

theorem gap_of_no_failure {V : Fin 3 → H ≃ₗᵢ[ℂ] L2 μ} (h : ¬ Failure V) :
    ∃ κ, 0 < κ ∧ AngularGap V κ := by
  by_contra! hh
  have he (n : ℕ) := hh (1/((n:ℝ)+4)) (by positivity)
  unfold AngularGap at he
  push Not at he
  choose f g hfg using he
  exact h ⟨f,g,hfg⟩

theorem goal_of_no_failure {V : Fin 3 → H ≃ₗᵢ[ℂ] L2 normalProduct}
    (h : ¬ Failure V) (μ : Measure X) [SeparableSpace (L2 μ)] (hμ : AtomlessMeasure μ) :
    Goal μ := by
  obtain ⟨κ,hκ,hV⟩ := gap_of_no_failure h
  exact goal_of_model V hκ hV μ hμ

theorem angular_inner (f g : L2 μ) : |(⟪f,g⟫_ℂ).im| ≤ angular f g := by
  let a : Test μ := ⟨fun _ => 1,1,zero_le_one,measurable_const, by simp⟩
  have he : a.act f = f := by
    apply Lp.ext
    filter_upwards [a.act_ae f] with x hx
    rw [hx]
    simp [a]
  simpa only [he,show a.level = 1 from rfl,one_mul] using a.angular_bound f g

theorem failure_inner {V : Fin 3 → H ≃ₗᵢ[ℂ] L2 μ} {f g : H} (hr : (⟪f,g⟫_ℂ).re = 0)
    {ε : ℝ} (he : ∀ j, angular (V j f) (V j g) < ε) : ‖⟪f,g⟫_ℂ‖ < ε := by
  have hh := (angular_inner _ _).trans_lt (he 0)
  rw [(V 0).inner_map_map] at hh
  have heq : ‖⟪f,g⟫_ℂ‖ = |(⟪f,g⟫_ℂ).im| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr]
    ring
  exact heq.trans_lt hh

theorem pair_synthesis {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (a b : ℂ) :
    ‖a • f + b • g‖^2 ≤ (1 + ‖⟪f,g⟫_ℂ‖) * (‖a‖^2 + ‖b‖^2) := by
  have he := Complex.re_le_norm (⟪a • f,b • g⟫_ℂ)
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj] at he
  rw [norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex,norm_smul,norm_smul,hf,hg,
    inner_smul_left,inner_smul_right]
  nlinarith only [he,mul_nonneg (norm_nonneg (⟪f,g⟫_ℂ)) (sq_nonneg (‖a‖ - ‖b‖))]

theorem pair_bessel {f g e : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (he : ‖e‖ = 1) :
    ‖⟪f,e⟫_ℂ‖^2 + ‖⟪g,e⟫_ℂ‖^2 ≤ 1 + ‖⟪f,g⟫_ℂ‖ := by
  let a := ⟪f,e⟫_ℂ
  let b := ⟪g,e⟫_ℂ
  let z := a • f + b • g
  have hh : ⟪e,z⟫_ℂ = ((‖a‖^2 + ‖b‖^2 : ℝ) : ℂ) := by
    unfold z
    rw [inner_add_right,inner_smul_right,inner_smul_right,← inner_conj_symm e f,
      ← inner_conj_symm e g]
    change a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = _
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      Complex.ofReal_add]
  have hc := norm_inner_le_norm (𝕜 := ℂ) e z
  rw [he,one_mul,hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hc
  change ‖a‖^2 + ‖b‖^2 ≤ _
  have hu := (pow_le_pow_left₀ (by positivity) hc 2).trans (pair_synthesis hf hg a b)
  nlinarith [norm_nonneg (⟪f,g⟫_ℂ)]

end OperatorPhaseRetrieval.Three

end
