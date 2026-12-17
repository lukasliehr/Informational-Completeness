import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import OperatorPhaseRetrieval.Three.Hilbert

/-! The reference probability space and the real linear isometry on deterministic labels. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

abbrev Paths := ℕ → ℝ
def normalProduct : Measure Paths := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance normalProbability : IsProbabilityMeasure normalProduct := by
  unfold normalProduct
  infer_instance

theorem coord_law (i : ℕ) :
    HasLaw (fun ω : Paths => ω i) (gaussianReal 0 1) normalProduct :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw

instance normalDiffuse : NullSingletonClass normalProduct := by
  constructor
  intro ω
  have hh := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) 0).measure_preimage
    (measurableSet_singleton (ω 0)).nullMeasurableSet
  have hz : gaussianReal 0 1 {ω 0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  rw [hz] at hh
  refine measure_mono_null ?_ hh
  exact Set.singleton_subset_iff.mpr (show ω ∈ (Function.eval 0 : Paths → ℝ) ⁻¹' {ω 0} from rfl)

theorem coord_indep : iIndepFun (fun (i : ℕ) (ω : Paths) => ω i) normalProduct :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ x => x) (fun _ => measurable_id)

def coord (i : ℕ) : Lp ℝ 2 normalProduct :=
  ((coord_law i).hasGaussianLaw.memLp_two).toLp _

theorem coord_ae (i : ℕ) : (coord i : Paths → ℝ) =ᵐ[normalProduct] fun ω => ω i :=
  MemLp.coeFn_toLp _

theorem coord_mean (i : ℕ) : ∫ ω, ω i ∂normalProduct = 0 := by
  simpa [Function.comp_def] using
    (coord_law i).integral_comp (f := fun x => x) measurable_id'.aestronglyMeasurable

theorem coord_second (i : ℕ) : ∫ ω, ω i * ω i ∂normalProduct = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  have ht := (coord_law i).integral_comp (f := fun x => x*x) (by fun_prop)
  simpa [Function.comp_def, pow_two] using ht.trans
    (by simpa [pow_two] using hv)

theorem coord_orthonormal : Orthonormal ℝ coord := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ ω, ω i * ω j ∂normalProduct := by
      apply integral_congr_ae
      filter_upwards [coord_ae i, coord_ae j] with ω hi hj
      rw [Real.inner_apply, hi, hj]
    _ = _ := by
      split_ifs with h
      · subst j; exact coord_second i
      · have ht := (coord_indep.indepFun h).integral_mul_eq_mul_integral
          (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
        simpa [Pi.mul_apply, coord_mean] using ht

theorem exists_noise {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [CompleteSpace T] (b : HilbertBasis ℕ ℝ T) :
    ∃ G : T →ₗᵢ[ℝ] Lp ℝ 2 normalProduct, ∀ i, G (b i) = coord i := by
  apply isometry_of_total b coord b.dense_span
  intro i j
  rw [orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp coord_orthonormal]

end OperatorPhaseRetrieval.Three

end

/-! No continuous modification of a process is needed for the white noise law. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

theorem finite_char (s : Finset ℕ) (u : ℕ → ℝ) (t : ℝ) :
    charFun (normalProduct.map (fun ω : Paths => ∑ i ∈ s, u i * ω i)) t =
      Complex.exp (-((↑(∑ i ∈ s, (u i)^2) : ℂ) * (t:ℂ)^2) / 2) := by
  let X (i : ℕ) (ω : Paths) := u i * ω i
  have hm (i) : Measurable (X i) := measurable_const.mul (measurable_pi_apply i)
  have hi : iIndepFun X normalProduct :=
    coord_indep.comp (fun i r => u i * r) (fun _ => measurable_const.mul measurable_id)
  have he (i) : charFun (normalProduct.map (X i)) t =
      Complex.exp (-((↑((u i)^2) : ℂ) * (t:ℂ)^2) / 2) := by
    unfold X
    rw [charFun_map_mul_comp (measurable_pi_apply i).aemeasurable, (coord_law i).map_eq,
      charFun_gaussianReal]
    simp [mul_pow, neg_div]
  change charFun (normalProduct.map (fun ω => ∑ i ∈ s, X i ω)) t = _
  rw [(hi.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hm i).aemeasurable),
    Finset.prod_apply]
  simp_rw [he]
  rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Finset.sum_mul, Complex.ofReal_sum]

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

theorem basis_char (b : HilbertBasis ℕ ℝ T) (G : T →ₗᵢ[ℝ] Lp ℝ 2 normalProduct)
    (hG : ∀ i, G (b i) = coord i) (s : Finset ℕ) (u : ℕ → ℝ) (t : ℝ) :
    charFun (normalProduct.map (G (∑ i ∈ s, u i • b i))) t =
      Complex.exp (-((↑(‖∑ i ∈ s, u i • b i‖^2) : ℂ) * (t:ℂ)^2) / 2) := by
  have hn : ‖∑ i ∈ s, u i • b i‖^2 = ∑ i ∈ s, (u i)^2 := by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    simp [pow_two]
  have hae : (G (∑ i ∈ s, u i • b i) : Paths → ℝ) =ᵐ[normalProduct]
      fun ω => ∑ i ∈ s, u i * ω i := by
    simp only [map_sum, map_smul, hG]
    refine (Lp.coeFn_finsetSum s (fun i => u i • coord i)).trans ?_
    have hco : ∀ᵐ ω ∂normalProduct, ∀ i : ℕ,
        (u i • coord i : Lp ℝ 2 normalProduct) ω = u i * ω i := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (u i) (coord i), coord_ae i] with ω hw hc
      rw [hw, Pi.smul_apply, hc, smul_eq_mul]
    filter_upwards [hco] with ω h
    simp only [Finset.sum_apply, h]
  rw [Measure.map_congr hae, hn, finite_char]

theorem noise_char (b : HilbertBasis ℕ ℝ T) (G : T →ₗᵢ[ℝ] Lp ℝ 2 normalProduct)
    (hG : ∀ i, G (b i) = coord i) (x : T) (t : ℝ) :
    charFun (normalProduct.map (G x)) t =
      Complex.exp (-((↑(‖x‖^2) : ℂ) * (t:ℂ)^2) / 2) := by
  let f (n : ℕ) := ∑ i ∈ Finset.range n, b.repr x i • b i
  have hf : Tendsto f atTop (𝓝 x) := (b.hasSum_repr x).tendsto_sum_nat
  have hL : Tendsto (fun n => G (f n)) atTop (𝓝 (G x)) :=
    (G.continuous.tendsto _).comp hf
  have hd := (tendstoInMeasure_of_tendsto_Lp hL).tendstoInDistribution
    (fun n => (Lp.aestronglyMeasurable (G (f n))).aemeasurable)
  have ht := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hd.tendsto t
  change Tendsto (fun n => charFun (normalProduct.map (G (f n))) t) _
    (𝓝 (charFun (normalProduct.map (G x)) t)) at ht
  simp only [f, basis_char b G hG] at ht
  apply tendsto_nhds_unique ht
  exact (show Continuous (fun z : T => Complex.exp (-((↑(‖z‖^2) : ℂ) * (t:ℂ)^2) / 2))
    by fun_prop).continuousAt.tendsto.comp hf

theorem noise_law (b : HilbertBasis ℕ ℝ T) (G : T →ₗᵢ[ℝ] Lp ℝ 2 normalProduct)
    (hG : ∀ i, G (b i) = coord i) (x : T) :
    HasLaw (G x) (gaussianReal 0 (‖x‖₊^2)) normalProduct := by
  have hm := (Lp.aestronglyMeasurable (G x)).aemeasurable
  have : IsProbabilityMeasure (normalProduct.map (G x)) :=
    Measure.isProbabilityMeasure_map hm
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  ext t
  rw [noise_char b G hG, charFun_gaussianReal]
  simp [neg_div]

end OperatorPhaseRetrieval.Three

end

/-! Joint Gaussianity and independence across arbitrary orthogonal sets of labels. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]

structure WhiteNoise (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T] where
  G : T →ₗᵢ[ℝ] Lp ℝ 2 normalProduct
  law : ∀ x, HasLaw (G x) (gaussianReal 0 (‖x‖₊^2)) normalProduct

theorem whiteNoise_exists (b : HilbertBasis ℕ ℝ T) :
    ∃ W : WhiteNoise T, ∀ i, W.G (b i) = coord i := by
  obtain ⟨G, hG⟩ := exists_noise b
  exact ⟨⟨G, noise_law b G hG⟩, hG⟩

namespace WhiteNoise
omit [CompleteSpace T]
variable (W : WhiteNoise T)

theorem mean (x : T) : ∫ ω, W.G x ω ∂normalProduct = 0 := by
  simpa [Function.comp_def] using
    (W.law x).integral_comp (f := fun a => a) measurable_id'.aestronglyMeasurable

theorem cov (x y : T) : covariance (W.G x) (W.G y) normalProduct = ⟪x,y⟫_ℝ := by
  unfold covariance
  rw [W.mean, W.mean, ← W.G.inner_map_map x y, MeasureTheory.L2.inner_def]
  simp [mul_comm]

theorem combination {ι : Type*} [Fintype ι] (u : ι → T) (a : ι → ℝ) :
    (W.G (∑ i, a i • u i) : Paths → ℝ) =ᵐ[normalProduct]
      fun ω => ∑ i, a i * W.G (u i) ω := by
  simp only [map_sum, map_smul]
  refine (Lp.coeFn_finsetSum Finset.univ (fun i => a i • W.G (u i))).trans ?_
  have h : ∀ᵐ ω ∂normalProduct, ∀ i, (a i • W.G (u i) : Lp ℝ 2 normalProduct) ω =
      a i * W.G (u i) ω := by
    rw [ae_all_iff]
    exact fun i => Lp.coeFn_smul (a i) (W.G (u i))
  filter_upwards [h] with ω hw
  simp only [Finset.sum_apply, hw]

theorem linear_form {ι : Type*} [Fintype ι] (u : ι → T)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ v, (fun ω => L (fun i => W.G (u i) ω)) =ᵐ[normalProduct] W.G v := by
  classical
  let a (i : ι) := L (Pi.single i (1 : ℝ))
  refine ⟨∑ i, a i • u i, ?_⟩
  apply EventuallyEq.trans _ (W.combination u a).symm
  apply Eventually.of_forall
  intro ω
  let r (i : ι) := W.G (u i) ω
  have he : (∑ i, r i • (Pi.single i (1 : ℝ) : ι → ℝ)) = r := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change L r = ∑ i, a i * r i
  calc
    _ = L (∑ i, r i • (Pi.single i (1 : ℝ) : ι → ℝ)) := congrArg L he.symm
    _ = _ := by simp [a, mul_comm]

theorem process {ι : Type*} (u : ι → T) :
    IsGaussianProcess (fun i ω => W.G (u i) ω) normalProduct := by
  constructor
  intro I
  let v : I → T := fun i => u i.val
  let Z (ω : Paths) (i : I) := W.G (v i) ω
  have hZ : AEMeasurable Z normalProduct := aemeasurable_pi_iff.mpr fun i => (W.law (v i)).aemeasurable
  constructor
  change IsGaussian (normalProduct.map Z)
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  obtain ⟨x,hx⟩ := W.linear_form v L
  refine ⟨0, ‖x‖₊^2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hZ]
  exact (Measure.map_congr hx).trans (W.law x).map_eq

theorem independent {ι κ : Type*} (u : ι → T) (v : κ → T)
    (h : ∀ i j, ⟪u i,v j⟫_ℝ = 0) :
    IndepFun (fun ω i => W.G (u i) ω) (fun ω j => W.G (v j) ω) normalProduct := by
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
  · convert W.process (Sum.elim u v) using 1
    ext i ω
    cases i <;> rfl
  · exact fun i => (W.law (u i)).aemeasurable
  · exact fun i => (W.law (v i)).aemeasurable
  · exact fun i j => (W.cov (u i) (v j)).trans (h i j)

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! The last-increment rule for every increasing family of closed label subspaces.
The target at this stage is the closed span of separated products. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] (W : WhiteNoise T)
local notation "C2" => Lp ℂ 2 normalProduct

def letter (x : T) : C2 := ((Lp.memLp (W.G x)).ofReal (K := ℂ)).toLp _

theorem letter_ae (x : T) :
    (W.letter x : Paths → ℂ) =ᵐ[normalProduct] fun ω => (W.G x ω : ℂ) :=
  MemLp.coeFn_toLp _

theorem letter_mean (x : T) : ∫ ω, W.letter x ω ∂normalProduct = 0 := by
  rw [integral_congr_ae (W.letter_ae x), integral_complex_ofReal, W.mean, Complex.ofReal_zero]

theorem letter_add (x y : T) : W.letter (x+y) = W.letter x + W.letter y := by
  apply Lp.ext
  filter_upwards [W.letter_ae (x+y), W.letter_ae x, W.letter_ae y,
    Lp.coeFn_add (W.letter x) (W.letter y), Lp.coeFn_add (W.G x) (W.G y)]
    with ω a b c d e
  simp only [a,b,c,d,e,map_add,Pi.add_apply,Complex.ofReal_add]

theorem letter_inner (x y : T) : ⟪W.letter x,W.letter y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  rw [← W.G.inner_map_map x y, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [W.letter_ae x,W.letter_ae y] with ω hx hy
  simp [RCLike.inner_apply,hx,hy]

def read (A : Submodule ℝ T) (ω : Paths) (x : A) := W.G x ω

/-- Dependence on a collection of labels, with null-set modifications allowed. -/
def Based (A : Submodule ℝ T) (f : Paths → ℂ) : Prop :=
  ∃ φ : (A → ℝ) → ℂ, Measurable φ ∧ (φ ∘ W.read A) =ᵐ[normalProduct] f

variable {W} {A B : Submodule ℝ T} {f g : Paths → ℂ}

theorem Based.mono (h : W.Based A f) (hle : A ≤ B) : W.Based B f := by
  obtain ⟨φ,hφ,he⟩ := h
  let r (z : B → ℝ) (x : A) := z (Submodule.inclusion hle x)
  have hr : Measurable r := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact ⟨φ ∘ r,hφ.comp hr,he⟩

theorem Based.congr (h : W.Based A f) (he : f =ᵐ[normalProduct] g) : W.Based A g := by
  obtain ⟨φ,hφ,hf⟩ := h
  exact ⟨φ,hφ,hf.trans he⟩

theorem Based.mul (hf : W.Based A f) (hg : W.Based A g) :
    W.Based A (fun ω => f ω * g ω) := by
  obtain ⟨φ,hφ,he⟩ := hf
  obtain ⟨ψ,hψ,hk⟩ := hg
  refine ⟨φ * ψ,hφ.mul hψ,?_⟩
  filter_upwards [he,hk] with ω ha hb
  exact congrArg₂ (· * ·) ha hb

theorem Based.inner (hf : W.Based A f) (hg : W.Based A g) :
    W.Based A (fun ω => ⟪f ω,g ω⟫_ℂ) := by
  obtain ⟨φ,hφ,he⟩ := hf
  obtain ⟨ψ,hψ,hk⟩ := hg
  refine ⟨fun z => ⟪φ z,ψ z⟫_ℂ, ?_, ?_⟩
  · exact continuous_inner.measurable.comp (hφ.prodMk hψ)
  · filter_upwards [he,hk] with ω ha hb
    exact congrArg₂ (fun x y : ℂ => ⟪x,y⟫_ℂ) ha hb

theorem Based.indep (hf : W.Based A f) (hg : W.Based Aᗮ g) : IndepFun f g normalProduct := by
  obtain ⟨φ,hφ,he⟩ := hf
  obtain ⟨ψ,hψ,hk⟩ := hg
  have hh : IndepFun (W.read A) (W.read Aᗮ) normalProduct :=
    W.independent (fun x : A => x.val) (fun y : Aᗮ => y.val)
      (fun x y => A.inner_right_of_mem_orthogonal x.property y.property)
  exact (hh.comp hφ hψ).congr he hk

variable (W)

theorem letter_based {x : T} (hx : x ∈ A) : W.Based A (W.letter x) :=
  ⟨fun z => (z ⟨x,hx⟩ : ℂ), (measurable_pi_apply _).complex_ofReal, (W.letter_ae x).symm⟩

theorem splits (hle : A ≤ B) [B.HasOrthogonalProjection] {x y : T}
    (hx : x ∈ Aᗮ) (hy : y ∈ Bᗮ) {p q : C2}
    (hp : W.Based A p) (hq : W.Based B q) :
    SplitsAt (W.letter x) p (W.letter y) q := by
  let u := B.starProjection x
  let v := x - u
  have hu : u ∈ B := by rw [show u = (B.orthogonalProjectionOnto x : T) from rfl]
                        exact (B.orthogonalProjectionOnto x).property
  have hv : v ∈ Bᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hu' : u ∈ Aᗮ := by
    have := (Aᗮ).sub_mem hx (Submodule.orthogonal_le hle hv)
    simpa [v] using this
  have hi := (hp.indep (W.letter_based hu')).symm
  have hq' := hp.mono hle
  refine ⟨W.letter u, W.letter v, hi, (hq'.indep (W.letter_based hv)).symm,
    ?_, ?_, ?_, ?_⟩
  · rw [← W.letter_add, show u + v = x by dsimp [v]; abel]
  · rw [letter_inner, B.inner_right_of_mem_orthogonal hu hy, Complex.ofReal_zero]
  · have hb := ((W.letter_based hu).mul hq').congr (product_ae hi).symm
    exact ((hb.inner hq).indep (W.letter_based hy)).symm
  · exact ((hq'.inner hq).indep ((W.letter_based hv).inner (W.letter_based hy))).symm

theorem last_increment {ι : Type*} (cut : ℝ → Submodule ℝ T)
    (ht : Monotone cut) [∀ t, (cut t).HasOrthogonalProjection]
    (t : ι → ℝ) (x : ι → T) (f : ι → C2) (hx : ∀ i, x i ∈ (cut (t i))ᗮ)
    (hf : ∀ i, W.Based (cut (t i)) (f i)) :
    ∃ hi : ∀ i, IndepFun (W.letter (x i)) (f i) normalProduct,
      let z := fun i => pastProduct (W.letter (x i)) (f i) (hi i)
      let w := fun i => tens (W.letter (x i)) (f i)
      ∃ U : generated w ≃ₗᵢ[ℂ] generated z,
        ∀ i, U (generator w i) = generator z i := by
  refine ⟨fun i => ((hf i).indep (W.letter_based (hx i))).symm, ?_⟩
  exact ordered_unitary t _ _ _ (fun i => W.letter_mean (x i))
    (fun i j h => W.splits (ht h) (hx i) (hx j) (hf i) (hf j))

end OperatorPhaseRetrieval.Three.WhiteNoise

end
