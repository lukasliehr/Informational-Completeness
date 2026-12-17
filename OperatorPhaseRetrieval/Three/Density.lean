import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import OperatorPhaseRetrieval.Three.Gaussian

/-! Density of exponential functions of the Gaussian letters, including infinite products
of labels. The characteristic function argument uses finite marginal measures. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal ComplexConjugate

def character (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
theorem char_measurable : Measurable character :=
  (show Continuous character by unfold character; fun_prop).measurable

@[simp] theorem char_norm (x : ℝ) : ‖character x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem char_neg (x : ℝ) : character (-x) = conj (character x) := by
  simp [character, ← Complex.exp_conj]

def cyl (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ) (ω : Paths) :=
  character (L (s.restrict ω))

theorem cyl_meas (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ) : Measurable (cyl s L) :=
  char_measurable.comp (L.continuous.measurable.comp
    (measurable_pi_lambda _ fun _ => measurable_pi_apply _))

theorem int_cyl {f : Paths → ℂ} (hf : Integrable f normalProduct)
    (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ) :
    Integrable (fun ω => cyl s L ω * f ω) normalProduct :=
  hf.bdd_mul (cyl_meas s L).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun _ => (char_norm _).le)

theorem weighted_transform (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ)
    {f : Paths → ℝ} (hf : Integrable f normalProduct) (hp : ∀ ω, 0 ≤ f ω) :
    charFunDual ((normalProduct.withDensity (fun ω => ENNReal.ofReal (f ω))).map s.restrict) L =
      ∫ ω, cyl s L ω * (f ω : ℂ) ∂normalProduct := by
  have hm : Measurable (s.restrict : Paths → (s → ℝ)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [charFunDual_apply, integral_map hm.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [ENNReal.toReal_ofReal (hp _), Complex.real_smul, cyl, character]
  rw [mul_comm]

theorem real_unique {f : Paths → ℝ} (hf : Integrable f normalProduct)
    (h : ∀ (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ),
      (∫ ω, cyl s L ω * (f ω : ℂ) ∂normalProduct) = 0) : f =ᵐ[normalProduct] 0 := by
  let p := fun ω => ENNReal.ofReal (f ω + |f ω|)
  let q := fun ω => ENNReal.ofReal |f ω|
  let P := normalProduct.withDensity p
  let Q := normalProduct.withDensity q
  have hp : ∀ ω, 0 ≤ f ω + |f ω| := by intro ω; linarith [neg_le_abs (f ω)]
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal (hf.add hf.abs).2
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hf.abs.2
  have he (s : Finset ℕ) : P.map s.restrict = Q.map s.restrict := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [show charFunDual (P.map s.restrict) L = _ from
      weighted_transform s L (hf.add hf.abs) hp,
      show charFunDual (Q.map s.restrict) L = _ from
      weighted_transform s L hf.abs (fun _ => abs_nonneg _)]
    simp only [Complex.ofReal_add, mul_add]
    have h₁ : Integrable (fun ω => cyl s L ω * (f ω : ℂ)) normalProduct :=
      int_cyl (f := fun ω => (f ω : ℂ)) hf.ofReal s L
    have h₂ : Integrable (fun ω => cyl s L ω * (↑|f ω| : ℂ)) normalProduct :=
      int_cyl (f := fun ω => (↑|f ω| : ℂ)) hf.abs.ofReal s L
    rw [integral_add h₁ h₂, h s L, zero_add]
  have heq : P = Q := IsProjectiveLimit.unique (P := fun s => Q.map s.restrict) he (fun _ => rfl)
  have he' : p =ᵐ[normalProduct] q :=
    (withDensity_eq_iff_of_sigmaFinite (hf.add hf.abs).aemeasurable.ennreal_ofReal
      hf.abs.aemeasurable.ennreal_ofReal).mp heq
  filter_upwards [he'] with ω ho
  have hs := congrArg ENNReal.toReal ho
  simp only [p, q, ENNReal.toReal_ofReal (hp _), ENNReal.toReal_ofReal (abs_nonneg _)] at hs
  exact add_eq_right.mp hs

theorem complex_unique {f : Paths → ℂ} (hf : Integrable f normalProduct)
    (h : ∀ (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ),
      (∫ ω, cyl s L ω * f ω ∂normalProduct) = 0) : f =ᵐ[normalProduct] 0 := by
  have hc : ∀ (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ),
      (∫ ω, cyl s L ω * conj (f ω) ∂normalProduct) = 0 := by
    intro s L
    have hh := congrArg (starRingEnd ℂ) (h s (-L))
    rw [← integral_conj, map_zero] at hh
    simpa only [cyl, neg_apply, char_neg, map_mul, starRingEnd_self_apply] using hh
  have hc' : Integrable (fun ω => conj (f ω)) normalProduct :=
    hf.norm.mono' hf.1.star (Eventually.of_forall fun x => (norm_star _).le)
  have hr : (fun ω => (f ω).re) =ᵐ[normalProduct] 0 := by
    apply real_unique hf.re
    intro s L
    simp only [RCLike.re_to_complex, Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
    rw [integral_div, integral_add (int_cyl hf s L) (int_cyl hc' s L), h, hc, zero_add, zero_div]
  have hi : (fun ω => (f ω).im) =ᵐ[normalProduct] 0 := by
    apply real_unique hf.im
    intro s L
    simp only [RCLike.im_to_complex, Complex.im_eq_sub_conj, ← mul_div_assoc, mul_sub]
    rw [integral_div, integral_sub (int_cyl hf s L) (int_cyl hc' s L), h, hc, sub_zero, zero_div]
  filter_upwards [hr,hi] with ω hr' hi'
  exact Complex.ext hr' hi'

def cylinderVector (s : Finset ℕ) (L : (s → ℝ) →L[ℝ] ℝ) : Lp ℂ 2 normalProduct :=
  ((memLp_top_of_bound (cyl_meas s L).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (char_norm _).le)).mono_exponent
      (show (2 : ℝ≥0∞) ≤ ∞ from le_top)).toLp _

abbrev Freq := Σ s : Finset ℕ, (s → ℝ) →L[ℝ] ℝ
def expVector (p : Freq) := cylinderVector p.1 p.2
set_option maxHeartbeats 600000 in
theorem cylinder_total :
    Total ℂ expVector := by
  unfold Total
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff]
  apply eq_bot_iff.mpr
  intro f hf
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply complex_unique ((Lp.memLp f).integrable (by norm_num))
  intro s L
  have hx : expVector ⟨s,-L⟩ ∈ Submodule.span ℂ (Set.range expVector) :=
    Submodule.subset_span (Set.mem_range_self _)
  have ho := Submodule.inner_right_of_mem_orthogonal hx hf
  change ⟪cylinderVector s (-L), f⟫_ℂ = 0 at ho
  rw [MeasureTheory.L2.inner_def] at ho
  refine Eq.trans (integral_congr_ae ?_) ho
  have ha : (cylinderVector s (-L) : Paths → ℂ) =ᵐ[normalProduct] cyl s (-L) :=
    MemLp.coeFn_toLp _
  filter_upwards [ha] with ω he
  simp [he, cyl, char_neg, RCLike.inner_apply, mul_comm]

end OperatorPhaseRetrieval.Three

end

/-! The Gaussian exponentials are total for the constructed coordinate noise. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T)

def wave (x : T) : Lp ℂ 2 normalProduct :=
  (MemLp.of_bound (p := 2) (char_measurable.comp_aemeasurable (W.law x).aemeasurable).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => (char_norm _).le)).toLp _

theorem wave_ae (x : T) : (W.wave x : Paths → ℂ) =ᵐ[normalProduct]
    fun ω => character (W.G x ω) := MemLp.coeFn_toLp _

theorem cylinder_in_range (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i)
    (p : Freq) : expVector p ∈ Set.range W.wave := by
  rcases p with ⟨s,L⟩
  let u (i : s) := b i
  obtain ⟨x,hx⟩ := W.linear_form u L
  refine ⟨x,Lp.ext ?_⟩
  have hc : ∀ᵐ ω ∂normalProduct, ∀ i : ℕ, W.G (b i) ω = ω i := by
    rw [ae_all_iff]
    intro i
    rw [hb]
    exact coord_ae i
  have he : (cylinderVector s L : Paths → ℂ) =ᵐ[normalProduct] cyl s L :=
    MemLp.coeFn_toLp _
  change (W.wave x : Paths → ℂ) =ᵐ[normalProduct] cylinderVector s L
  refine (W.wave_ae x).trans (EventuallyEq.trans ?_ he.symm)
  filter_upwards [hc,hx] with ω ho hy
  rw [← hy]
  unfold cyl
  congr 2
  exact funext fun i => ho i

theorem wave_total (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i) :
    Total ℂ W.wave := by
  unfold Total
  apply top_unique
  rw [← show (Submodule.span ℂ (Set.range expVector)).topologicalClosure = ⊤ from cylinder_total]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono
    (Set.range_subset_iff.mpr (W.cylinder_in_range b hb)))

theorem family_independent {ι : Type*} (x : ι → T)
    (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = 0) :
    iIndepFun (fun i ω => W.G (x i) ω) normalProduct := by
  rw [iIndepFun_iff_finset]
  intro s
  apply HasGaussianLaw.iIndepFun_of_covariance_eq_zero
  · exact (W.process x).hasGaussianLaw s
  · intro i j hij
    exact (W.cov (x i) (x j)).trans (h i j (fun he => hij (Subtype.ext he)))

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Exact scalar identities used to approximate exponentials by separated words. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

def stepFactor (x : ℝ) : ℂ := 1 + Complex.I * x

theorem step_norm_sq (x : ℝ) : ‖stepFactor x‖^2 = 1 + x^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [stepFactor, pow_two]

theorem step_second (v : ℝ≥0) :
    ∫ x, ‖stepFactor x‖^2 ∂gaussianReal 0 v = 1 + (v:ℝ) := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero] at hv
  have hi : MemLp id 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' _ (by norm_num)
  simp_rw [step_norm_sq]
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := hi.integrable_sq
  rw [integral_add (integrable_const _) hi2, hv]
  simp

theorem char_integral_neg (v : ℝ≥0) :
    ∫ x, conj (character x) ∂gaussianReal 0 v = Complex.exp (-(v:ℂ)/2) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) (-1)
  rw [charFun_apply] at h
  simpa [← char_neg, character, Real.inner_apply, ← Complex.exp_conj, neg_div] using h

theorem char_derivative_neg (v : ℝ≥0) :
    Complex.I * (∫ x, (x:ℂ) * conj (character x) ∂gaussianReal 0 v) =
      Complex.exp (-(v:ℂ)/2) * v := by
  have hd : HasDerivAt (charFun (gaussianReal 0 v))
      (Complex.exp (-(v:ℂ)/2) * v) (-1) := by
    have hu := ((((hasDerivAt_id' (-1 : ℝ)).ofReal_comp.pow 2).const_mul
      (v:ℂ)).neg.div_const (2:ℂ)).cexp
    rw [show charFun (gaussianReal 0 v) =
      fun t : ℝ => Complex.exp (-((v:ℂ) * (t:ℂ)^2)/2) from by
        ext t; rw [charFun_gaussianReal]; simp [neg_div]]
    convert hu using 1
    · rfl
    · simp [Pi.pow_apply]
  have he := iteratedDeriv_charFun (μ := gaussianReal 0 v) (n := 1) (t := -1)
    (memLp_id_gaussianReal' _ (by norm_num))
  rw [iteratedDeriv_one, hd.deriv] at he
  simpa [character, ← Complex.exp_conj] using he.symm

theorem step_char (v : ℝ≥0) :
    (∫ x, stepFactor x * conj (character x) ∂gaussianReal 0 v) =
      (1 + (v:ℂ)) * Complex.exp (-(v:ℂ)/2) := by
  let μ := gaussianReal 0 v
  have hc : Integrable (fun x => conj (character x)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact char_measurable.aestronglyMeasurable.star
    · exact Eventually.of_forall fun x => by simp
  have hi : Integrable (fun x : ℝ => (x:ℂ) * conj (character x)) μ := by
    have hx : Integrable (fun x : ℝ => (x:ℂ)) μ :=
      (IsGaussian.hasGaussianLaw_id (μ := μ)).integrable.ofReal
    simpa only [mul_comm] using hx.bdd_mul hc.1
      (c := 1) (Eventually.of_forall fun x => by simp)
  simp only [stepFactor, add_mul, one_mul, mul_assoc]
  rw [integral_add hc (hi.const_mul _), integral_const_mul, char_derivative_neg, char_integral_neg]
  ring

end OperatorPhaseRetrieval.Three

end

/-! Approximation of a Gaussian exponential using independent increments. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] (W : WhiteNoise T)
local notation "C2" => Lp ℂ 2 normalProduct

theorem wave_norm (x : T) : ‖W.wave x‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _ω : Paths, (1:ℝ) ∂normalProduct := by
      apply integral_congr_ae
      filter_upwards [W.wave_ae x] with ω he
      rw [real_inner_self_eq_norm_sq, he, char_norm, one_pow]
    _ = 1 := by simp

variable {n : ℕ}

def factors (u : Fin n → T) (ω : Paths) : ℂ := ∏ j, stepFactor (W.G (u j) ω)

theorem factors_second (u : Fin n → T)
    (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = 0)
    {v : ℝ} (hv : ∀ i, ‖u i‖ ^ 2 = v) :
    ∫ ω, ‖W.factors u ω‖ ^ 2 ∂normalProduct = (1+v)^n := by
  have he (i : Fin n) : ∫ ω, ‖stepFactor (W.G (u i) ω)‖^2 ∂normalProduct = 1+v := by
    refine ((W.law (u i)).integral_comp (f := fun x => ‖stepFactor x‖^2)
      (by unfold stepFactor; fun_prop)).trans ?_
    rw [step_second]
    simp [hv]
  simp only [factors, norm_prod, ← Finset.prod_pow]
  rw [(W.family_independent u hu).integral_fun_prod_comp
    (f := fun _ x => ‖stepFactor x‖^2) (fun i => (W.law (u i)).aemeasurable)
    (fun _ => by unfold stepFactor; fun_prop)]
  simp [he]

theorem wave_sum (u : Fin n → T) :
    (W.wave (∑ i, u i) : Paths → ℂ) =ᵐ[normalProduct]
      fun ω => ∏ i, character (W.G (u i) ω) := by
  refine (W.wave_ae _).trans ?_
  have h := W.combination u (fun _ => 1)
  simp only [one_smul, one_mul] at h
  filter_upwards [h] with ω he
  simp only [he, character, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem factors_cross (u : Fin n → T)
    (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = 0)
    {v : ℝ} (hv : ∀ i, ‖u i‖ ^ 2 = v) (p : C2)
    (hp : (p : Paths → ℂ) =ᵐ[normalProduct] W.factors u) :
    ⟪W.wave (∑ i, u i), p⟫_ℂ =
      (1 + (v:ℂ))^n * Complex.exp (-(n:ℂ) * v / 2) := by
  have he (i : Fin n) :
      ∫ ω, stepFactor (W.G (u i) ω) * conj (character (W.G (u i) ω)) ∂normalProduct =
        (1 + (v:ℂ)) * Complex.exp (-(v:ℂ)/2) := by
    refine ((W.law (u i)).integral_comp (f := fun x => stepFactor x * conj (character x))
      (by unfold stepFactor character; fun_prop)).trans ?_
    rw [step_char]
    simp [hv]
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ ω, ∏ i, stepFactor (W.G (u i) ω) * conj (character (W.G (u i) ω))
        ∂normalProduct := by
      apply integral_congr_ae
      filter_upwards [hp,W.wave_sum u] with ω h₁ h₂
      rw [RCLike.inner_apply,h₁,h₂,map_prod,Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [(W.family_independent u hu).integral_fun_prod_comp
        (f := fun _ x => stepFactor x * conj (character x))
        (fun i => (W.law (u i)).aemeasurable) (fun _ => by unfold stepFactor character; fun_prop)]
      simp_rw [he]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Complex.exp_nat_mul]
      congr 2
      ring

theorem factors_error (u : Fin n → T)
    (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = 0)
    {v : ℝ} (hv : ∀ i, ‖u i‖ ^ 2 = v) (p : C2)
    (hp : (p : Paths → ℂ) =ᵐ[normalProduct] W.factors u) :
    ‖(Real.exp (n*v/2) : ℂ) • W.wave (∑ i, u i) - p‖^2 =
      Real.exp (n*v) - (1+v)^n := by
  have hn : ‖p‖^2 = (1+v)^n := by
    rw [← W.factors_second u hu hv, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp] with ω he
    rw [real_inner_self_eq_norm_sq, he]
  have hx : Real.exp (n*v/2)^2 = Real.exp (n*v) := by
    rw [pow_two, ← Real.exp_add, add_halves]
  have hs : (Real.exp (n*v/2) : ℂ) * Complex.exp (-(n:ℂ) * v / 2) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, mul_pow, W.wave_norm, inner_smul_left,
    W.factors_cross u hu hv p hp, Complex.conj_ofReal, mul_left_comm, hs, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, hx, hn]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    RCLike.re_to_complex, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  ring

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! A density criterion with explicit equal-energy partitions.
Use with the closed span of the constant and separated products. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] (W : WhiteNoise T)
local notation "C2" => Lp ℂ 2 normalProduct

theorem wave_mem (A : Submodule ℂ C2) (hc : IsClosed (A : Set C2)) (x : T)
    (h : ∀ n : ℕ, 0 < n → ∃ u : Fin n → T,
      (∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = 0) ∧ (∑ i, u i) = x ∧
      (∀ i, ‖u i‖ ^ 2 = ‖x‖^2 / n) ∧ ∃ p ∈ A, (p : Paths → ℂ) =ᵐ[normalProduct] W.factors u) :
    W.wave x ∈ A := by
  let v := ‖x‖^2
  let y := (Real.exp (v/2) : ℂ) • W.wave x
  have ha (n : ℕ) : ∃ p ∈ A, 0 < n → ‖y - p‖^2 = Real.exp v - (1+v/n)^n := by
    by_cases hn : 0 < n
    · obtain ⟨u,ho,hs,hv,p,hp,he⟩ := h n hn
      refine ⟨p,hp,fun _ => ?_⟩
      have hh := W.factors_error u ho hv p he
      rw [hs, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)] at hh
      exact hh
    · exact ⟨0,A.zero_mem,fun h => (hn h).elim⟩
  choose p hp hq using ha
  have ht : Tendsto p atTop (𝓝 y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu := (tendsto_const_nhds (x := Real.exp v)).sub (Real.tendsto_one_add_div_pow_exp v)
    rw [sub_self] at hu
    have hs := hu.sqrt
    rw [Real.sqrt_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← hq n hn, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  have hy : y ∈ A := hc.mem_of_tendsto ht (Eventually.of_forall hp)
  have he := A.smul_mem ((Real.exp (v/2) : ℂ)⁻¹) hy
  have hn : (Real.exp (v/2) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero _
  simpa only [y, smul_smul, inv_mul_cancel₀ hn, one_smul] using he

theorem dense_of_products (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i)
    (A : Submodule ℂ C2) (hc : IsClosed (A : Set C2))
    (h : ∀ (x : T) (n : ℕ), 0 < n → ∃ u : Fin n → T,
      (∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = 0) ∧ (∑ i, u i) = x ∧
      (∀ i, ‖u i‖ ^ 2 = ‖x‖^2 / n) ∧ ∃ p ∈ A, (p : Paths → ℂ) =ᵐ[normalProduct] W.factors u) :
    A = ⊤ := by
  apply top_unique
  rw [← show (Submodule.span ℂ (Set.range W.wave)).topologicalClosure = ⊤ from W.wave_total b hb]
  apply Submodule.topologicalClosure_minimal _ _ hc
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x => W.wave_mem A hc x (h x))

end OperatorPhaseRetrieval.Three.WhiteNoise

end
