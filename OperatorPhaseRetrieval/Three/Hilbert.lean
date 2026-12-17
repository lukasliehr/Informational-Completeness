import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-! Extension on ordered words via the closed linear span of the graph. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

def Total (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] (u : ι → G) : Prop :=
  (Submodule.span 𝕜 (Set.range u)).topologicalClosure = ⊤

omit [CompleteSpace E] in
private theorem onto_of_total {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [CompleteSpace G] (A : G →ₗᵢ[𝕜] E) (u : ι → E) (hu : Total 𝕜 u)
    (h : ∀ i, ∃ z, A z = u i) : Function.Surjective A := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← show (Submodule.span 𝕜 (Set.range u)).topologicalClosure = ⊤ from hu]
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  · exact A.isometry.isClosedEmbedding.isClosed_range

theorem isometry_of_total (u : ι → E) (v : ι → F)
    (hu : Total 𝕜 u)
    (hg : ∀ i j, ⟪u i,u j⟫_𝕜 = ⟪v i,v j⟫_𝕜) :
    ∃ U : E →ₗᵢ[𝕜] F, ∀ i, U (u i) = v i := by
  let g : ι → E × F := fun i => (u i, v i)
  let S := Submodule.span 𝕜 (Set.range g)
  have he (x y : E × F) (hx : x ∈ S) (hy : y ∈ S) :
      ⟪x.1,y.1⟫_𝕜 = ⟪x.2,y.2⟫_𝕜 := by
    refine Submodule.span_induction₂ (p := fun x y _ _ =>
      ⟪x.1,y.1⟫_𝕜 = ⟪x.2,y.2⟫_𝕜) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact hg i j
    · intros; simp
    · intros; simp
    · intro a b c _ _ _ h₁ h₂
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, h₁, h₂]
    · intro a b c _ _ _ h₁ h₂
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right, h₁, h₂]
    · intro a b c _ _ h
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, h]
    · intro a b c _ _ h
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, h]
  let R := S.topologicalClosure
  have hn (z : R) : ‖z.val.1‖ = ‖z.val.2‖ := by
    have hc : IsClosed {w : E × F | ‖w.1‖ = ‖w.2‖} :=
      isClosed_eq continuous_fst.norm continuous_snd.norm
    have ha : (S : Set (E × F)) ⊆ {w | ‖w.1‖ = ‖w.2‖} := by
      intro w hw
      change ‖w.1‖ = ‖w.2‖
      rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜) w.2, he w w hw hw]
    exact closure_minimal ha hc z.property
  have : CompleteSpace R := (show IsClosed (R : Set (E × F)) from isClosed_closure).completeSpace_coe
  let A : R →ₗᵢ[𝕜] E :=
    { toLinearMap := (LinearMap.fst 𝕜 E F).comp R.subtype
      norm_map' := by
        intro z
        change ‖z.val.1‖ = ‖z.val‖
        rw [Prod.norm_def, hn, max_self] }
  let B : R →ₗᵢ[𝕜] F :=
    { toLinearMap := (LinearMap.snd 𝕜 E F).comp R.subtype
      norm_map' := by
        intro z
        change ‖z.val.2‖ = ‖z.val‖
        rw [Prod.norm_def, hn, max_self] }
  let w (i) : R := ⟨g i, S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))⟩
  let e := LinearIsometryEquiv.ofSurjective A (onto_of_total A u hu (fun i => ⟨w i,rfl⟩))
  refine ⟨B.comp e.symm.toLinearIsometry, fun i => ?_⟩
  change B (e.symm (e (w i))) = B (w i)
  rw [e.symm_apply_apply]

theorem unitary_of_total (u : ι → E) (v : ι → F)
    (hu : Total 𝕜 u) (hv : Total 𝕜 v)
    (hg : ∀ i j, ⟪u i,u j⟫_𝕜 = ⟪v i,v j⟫_𝕜) :
    ∃ U : E ≃ₗᵢ[𝕜] F, ∀ i, U (u i) = v i := by
  obtain ⟨A,hA⟩ := isometry_of_total u v hu hg
  exact ⟨LinearIsometryEquiv.ofSurjective A
    (onto_of_total A v hv (fun i => ⟨u i,hA i⟩)), hA⟩

end OperatorPhaseRetrieval.Three

end

/-! Products of independent factors, and the Gram calculation at different cuts. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
local notation "K" => Lp ℂ 2 μ

theorem mem_product {x f : K} (h : IndepFun x f μ) :
    MemLp (fun ω => x ω * f ω) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable x).mul (Lp.aestronglyMeasurable f))).mpr
  have hh := h.comp (φ := fun z : ℂ => ‖z‖^2) (ψ := fun z : ℂ => ‖z‖^2)
    (by fun_prop) (by fun_prop)
  have hi := hh.integrable_mul
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x))
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
  change Integrable (fun ω => ‖x ω * f ω‖ ^ 2) μ
  simp only [norm_mul, mul_pow]
  exact hi

def pastProduct (x f : K) (h : IndepFun x f μ) : K := (mem_product h).toLp _

theorem product_ae {x f : K} (h : IndepFun x f μ) :
    (pastProduct x f h : Ω → ℂ) =ᵐ[μ] fun ω => x ω * f ω := MemLp.coeFn_toLp _

theorem product_inner (x y f g : K) (hx : IndepFun x f μ) (hy : IndepFun y g μ)
    (h : IndepFun (fun ω => ⟪x ω,y ω⟫_ℂ) (fun ω => ⟪f ω,g ω⟫_ℂ) μ) :
    ⟪pastProduct x f hx,pastProduct y g hy⟫_ℂ = ⟪x,y⟫_ℂ * ⟪f,g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← h.integral_fun_mul_eq_mul_integral
      ((Lp.aestronglyMeasurable x).inner (Lp.aestronglyMeasurable y))
      ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g))]
  apply integral_congr_ae
  filter_upwards [product_ae hx, product_ae hy] with ω ha hb
  rw [ha,hb]
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem past_orthogonal (u y g : K) (hy : IndepFun y g μ)
    (hm : ∫ ω, y ω ∂μ = 0)
    (h : IndepFun y (fun ω => ⟪u ω,g ω⟫_ℂ) μ) :
    ⟪u,pastProduct y g hy⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ ω, y ω * ⟪u ω,g ω⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [product_ae hy] with ω he
      simp only [he, RCLike.inner_apply, mul_assoc]
    _ = 0 := by
      rw [h.integral_fun_mul_eq_mul_integral (Lp.aestronglyMeasurable y)
        ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable g)), hm, zero_mul]

theorem split_product (x x₀ x₁ f : K) (hx : IndepFun x f μ)
    (h₀ : IndepFun x₀ f μ) (h₁ : IndepFun x₁ f μ) (he : x = x₀ + x₁) :
    pastProduct x f hx = pastProduct x₀ f h₀ + pastProduct x₁ f h₁ := by
  subst x
  apply Lp.ext
  filter_upwards [product_ae hx, product_ae h₀, product_ae h₁, Lp.coeFn_add x₀ x₁,
    Lp.coeFn_add (pastProduct x₀ f h₀) (pastProduct x₁ f h₁)] with ω a b c d e
  simp only [a, e, Pi.add_apply, d, b, c, add_mul]

theorem ordered_inner (x x₀ x₁ y f g : K) (hx : IndepFun x f μ)
    (h₀ : IndepFun x₀ f μ) (h₁ : IndepFun x₁ f μ) (hy : IndepFun y g μ)
    (he : x = x₀ + x₁) (ho : ⟪x₀,y⟫_ℂ = 0)
    (hm : ∫ ω, y ω ∂μ = 0)
    (hp : IndepFun y (fun ω => ⟪pastProduct x₀ f h₀ ω,g ω⟫_ℂ) μ)
    (hf : IndepFun (fun ω => ⟪x₁ ω,y ω⟫_ℂ) (fun ω => ⟪f ω,g ω⟫_ℂ) μ) :
    ⟪pastProduct x f hx,pastProduct y g hy⟫_ℂ = ⟪x,y⟫_ℂ * ⟪f,g⟫_ℂ := by
  rw [split_product x x₀ x₁ f hx h₀ h₁ he, inner_add_left,
    past_orthogonal _ _ _ hy hm hp, product_inner _ _ _ _ h₁ hy hf,
    he, inner_add_left, ho, zero_add, zero_add]

end OperatorPhaseRetrieval.Three

end

/-! The ordered Hilbert tensor is defined as a closed span in the genuine completion.
The extension theorem only needs the inner product calculation for two ordered generators. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three

open UniformSpace MeasureTheory ProbabilityTheory
open scoped InnerProductSpace TensorProduct

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def generated (u : ι → E) := (Submodule.span ℂ (Set.range u)).topologicalClosure

instance generatedComplete [CompleteSpace E] (u : ι → E) : CompleteSpace (generated u) :=
  (show IsClosed (generated u : Set E) from isClosed_closure).completeSpace_coe

def generator (u : ι → E) (i : ι) : generated u :=
  ⟨u i, (Submodule.span ℂ (Set.range u)).le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self i))⟩

theorem generator_total (u : ι → E) : Total ℂ (generator u) := by
  apply top_unique
  intro x _
  apply closure_subtype.mpr
  apply closure_mono _ x.property
  have he : Submodule.span ℂ (Set.range u) ≤
      Submodule.map (generated u).subtype (Submodule.span ℂ (Set.range (generator u))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨generator u i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  exact he

abbrev HT (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Completion (E ⊗[ℂ] F)

def tens (x : E) (y : F) : HT E F := ↑(x ⊗ₜ[ℂ] y)

theorem tens_inner (x x' : E) (y y' : F) :
    ⟪tens x y,tens x' y'⟫_ℂ = ⟪x,x'⟫_ℂ * ⟪y,y'⟫_ℂ := by
  unfold tens
  rw [Completion.inner_coe, TensorProduct.inner_tmul]

/-- Complete the algebraic specification after the last ordered letter. -/
theorem tensor_unitary {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    (x : ι → E) (y : ι → F) (z : ι → G)
    (h : ∀ i j, ⟪z i,z j⟫_ℂ = ⟪x i,x j⟫_ℂ * ⟪y i,y j⟫_ℂ) :
    ∃ U : generated (fun i => tens (x i) (y i)) ≃ₗᵢ[ℂ] generated z,
      ∀ i, U (generator (fun j => tens (x j) (y j)) i) = generator z i := by
  apply unitary_of_total _ _ (generator_total _) (generator_total _)
  intro i j
  change ⟪tens (x i) (y i),tens (x j) (y j)⟫_ℂ = ⟪z i,z j⟫_ℂ
  rw [tens_inner, h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
local notation "K" => Lp ℂ 2 μ

/-- A generator indexed by a time cut consists of a last increment x and a past factor f.
For ordered cuts the first increment splits into a past piece and a common future piece. -/
def SplitsAt (x f y g : K) : Prop :=
  ∃ x₀ x₁ : K, ∃ h₀ : IndepFun x₀ f μ, IndepFun x₁ f μ ∧
    x = x₀ + x₁ ∧ ⟪x₀,y⟫_ℂ = 0 ∧
    IndepFun y (fun ω => ⟪pastProduct x₀ f h₀ ω,g ω⟫_ℂ) μ ∧
    IndepFun (fun ω => ⟪x₁ ω,y ω⟫_ℂ) (fun ω => ⟪f ω,g ω⟫_ℂ) μ

theorem ordered_unitary (t : ι → ℝ) (x f : ι → K) (hi : ∀ i, IndepFun (x i) (f i) μ)
    (hm : ∀ i, ∫ ω, x i ω ∂μ = 0)
    (hs : ∀ i j, t i ≤ t j → SplitsAt (x i) (f i) (x j) (f j)) :
    let z := fun i => pastProduct (x i) (f i) (hi i)
    let w := fun i => tens (x i) (f i)
    ∃ U : generated w ≃ₗᵢ[ℂ] generated z,
      ∀ i, U (generator w i) = generator z i := by
  intro z w
  have he (i j : ι) (hij : t i ≤ t j) :
      ⟪z i,z j⟫_ℂ = ⟪x i,x j⟫_ℂ * ⟪f i,f j⟫_ℂ := by
    obtain ⟨u,v,hu,hv,heq,ho,hp,hf⟩ := hs i j hij
    exact ordered_inner _ _ _ _ _ _ (hi i) hu hv (hi j) heq ho (hm j) hp hf
  apply tensor_unitary x f z
  intro i j
  rcases le_total (t i) (t j) with h | h
  · exact he i j h
  · rw [← inner_conj_symm, he j i h, map_mul, inner_conj_symm, inner_conj_symm]

end OperatorPhaseRetrieval.Three

end

/-! A fixed countable label space absorbs all separable multiplicity spaces. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open TopologicalSpace UniformSpace
open scoped InnerProductSpace TensorProduct

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem tensor_separable [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace (E ⊗[𝕜] F) := by
  let f : (Σ n : ℕ, Fin n → E × F) → E ⊗[𝕜] F :=
    fun p => ∑ i, (p.2 i).1 ⊗ₜ[𝕜] (p.2 i).2
  have hc : Continuous f := by
    apply continuous_sigma_iff.mpr
    intro n
    dsimp only [f]
    refine continuous_finsetSum (f := fun i (a : Fin n → E × F) =>
      (a i).1 ⊗ₜ[𝕜] (a i).2) Finset.univ ?_
    intro i _
    exact TensorProduct.continuous_tmul.comp (continuous_apply i)
  have he : Function.Surjective f := by
    intro z
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq z
    exact ⟨⟨n,fun i => (x i,y i)⟩,h.symm⟩
  exact he.denseRange.separableSpace hc

theorem basis_countable [SeparableSpace E] {ι : Type*} {b : ι → E} (hb : Orthonormal 𝕜 b) :
    Countable ι := by
  let B : ι → Set E := fun i => Metric.ball (b i) (1/2)
  refine Pairwise.countable_of_isOpen_disjoint (s := B) ?_ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have h : dist (b i) (b j) < 1 := by
    have hi := Metric.mem_ball.mp hxi
    have hj := Metric.mem_ball.mp hxj
    rw [dist_comm] at hi
    linarith [dist_triangle (b i) x (b j)]
  rw [dist_eq_norm] at h
  have hd := norm_sub_sq (𝕜 := 𝕜) (b i) (b j)
  rw [hb.1 i,hb.1 j,hb.2 hij,map_zero] at hd
  nlinarith [norm_nonneg (b i - b j)]

theorem embedding_of_sequence [SeparableSpace E] [CompleteSpace F]
    {u : ℕ → F} (hu : Orthonormal 𝕜 u) : Nonempty (E →ₗᵢ[𝕜] F) := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis 𝕜 (Completion E)
  have : Countable w := basis_countable b.orthonormal
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat w
  have h := hu.comp f hf
  have he (i j : w) : ⟪b i,b j⟫_𝕜 = ⟪(u ∘ f) i,(u ∘ f) j⟫_𝕜 := by
    classical
    rw [orthonormal_iff_ite.mp b.orthonormal,orthonormal_iff_ite.mp h]
  obtain ⟨V,_⟩ := isometry_of_total b (u ∘ f) b.dense_span he
  exact ⟨V.comp Completion.toComplₗᵢ⟩

end OperatorPhaseRetrieval.Three

end

/-! Equivariant Hilbert space absorption. Mutual isometric embeddings
intertwining a family of projections give an intertwining unitary. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem total_of_tests [CompleteSpace E] {ι : Type*} (u : ι → E)
    (h : ∀ x, (∀ i, ⟪u i,x⟫_𝕜 = 0) → x = 0) : Total 𝕜 u := by
  let M := Submodule.span 𝕜 (Set.range u)
  have he : Mᗮ = ⊥ := by
    refine bot_unique ?_
    intro x hx
    rw [Submodule.mem_bot]
    exact h x fun i => M.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self i)) hx
  change M.topologicalClosure = ⊤
  rw [← M.orthogonal_orthogonal_eq_closure,he,Submodule.bot_orthogonal_eq_top]

namespace Absorption
variable (A : E →ₗᵢ[𝕜] F) (B : F →ₗᵢ[𝕜] E)

abbrev Missing := (LinearMap.range B.toLinearMap)ᗮ

def chain : ℕ → Missing B → E
  | 0, d => d.val
  | n+1, d => B (A (chain n d))

def rest := (Submodule.span 𝕜 (Set.range
  (fun p : ℕ × Missing B => A (chain A B p.1 p.2))))ᗮ

abbrev Idx := (ℕ × Missing B) ⊕ rest A B

def left : Idx A B → E
  | .inl p => chain A B p.1 p.2
  | .inr y => B y.val

def right : Idx A B → F
  | .inl p => A (chain A B p.1 p.2)
  | .inr y => y.val

theorem mem_rest (y : F) :
    y ∈ rest A B ↔ ∀ n d, ⟪A (chain A B n d),y⟫_𝕜 = 0 := by
  constructor
  · intro h n d
    exact h _ (Submodule.subset_span (Set.mem_range_self (n,d)))
  · intro h v hv
    refine Submodule.span_induction (p := fun v _ => ⟪v,y⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨p,rfl⟩
      exact h p.1 p.2
    · exact inner_zero_left _
    · intro a b _ _ ha hb; rw [inner_add_left,ha,hb,add_zero]
    · intro c v _ hv; rw [inner_smul_left,hv,mul_zero]

theorem left_orth (n : ℕ) (d : Missing B) (y : rest A B) :
    ⟪chain A B n d,B y.val⟫_𝕜 = 0 := by
  cases n with
  | zero =>
    rw [chain,inner_eq_zero_symm]
    exact d.property _ ⟨y.val,rfl⟩
  | succ n =>
    rw [chain,B.inner_map_map]
    exact (mem_rest A B _).mp y.property n d

theorem gram (i j : Idx A B) :
    ⟪left A B i,left A B j⟫_𝕜 = ⟪right A B i,right A B j⟫_𝕜 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (A.inner_map_map _ _).symm
    | inr j => exact (left_orth A B _ _ _).trans ((mem_rest A B _).mp j.property _ _).symm
  | inr i =>
    cases j with
    | inr j => exact B.inner_map_map _ _
    | inl j =>
      rw [← inner_conj_symm,← inner_conj_symm (𝕜 := 𝕜) (right A B _) (right A B _)]
      exact congrArg _ ((left_orth A B _ _ _).trans ((mem_rest A B _).mp i.property _ _).symm)

theorem right_total [CompleteSpace F] : Total 𝕜 (right A B) := by
  apply total_of_tests
  intro y hy
  have hm := (mem_rest A B y).mpr (fun n d => hy (.inl (n,d)))
  exact inner_self_eq_zero.mp (hy (.inr ⟨y,hm⟩))

theorem left_total [CompleteSpace E] [CompleteSpace F] : Total 𝕜 (left A B) := by
  apply total_of_tests
  intro x hx
  let M := LinearMap.range B.toLinearMap
  have hc : IsClosed (M : Set E) := B.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace M := hc.completeSpace_coe
  have hm : x ∈ Mᗮᗮ := fun d hd => hx (.inl (0,⟨d,hd⟩))
  rw [M.orthogonal_orthogonal] at hm
  obtain ⟨y,rfl⟩ := hm
  have hy : y ∈ rest A B := by
    apply (mem_rest A B y).mpr
    intro n d
    rw [← B.inner_map_map]
    exact hx (.inl (n+1,d))
  exact inner_self_eq_zero.mp (hx (.inr ⟨y,hy⟩))

theorem exists_equiv [CompleteSpace E] [CompleteSpace F] :
    ∃ U : E ≃ₗᵢ[𝕜] F, ∀ i, U (left A B i) = right A B i :=
  unitary_of_total _ _ (left_total A B) (right_total A B) (gram A B)

end Absorption
end OperatorPhaseRetrieval.Three

end

/-! No measurable choice of time-dependent bases is required for mutual
embeddings. The same unitary works for every member of the family. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Absorption
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable (A : E →ₗᵢ[𝕜] F) (B : F →ₗᵢ[𝕜] E)
variable (P : E →L[𝕜] E) (Q : F →L[𝕜] F)
    (hp : ∀ x y, ⟪x,P y⟫_𝕜 = ⟪P x,y⟫_𝕜)
    (hq : ∀ x y, ⟪x,Q y⟫_𝕜 = ⟪Q x,y⟫_𝕜)
    (ha : ∀ x, Q (A x) = A (P x))
    (hb : ∀ y, P (B y) = B (Q y))

include hp hb in
theorem missing_stable (d : Missing B) : P d.val ∈ Missing B := by
  rintro _ ⟨y,rfl⟩
  change ⟪B y,P d.val⟫_𝕜 = 0
  rw [hp,hb]
  exact d.property _ ⟨Q y,rfl⟩

include ha hb in
theorem chain_stable (n : ℕ) (d : Missing B) (hd : P d.val ∈ Missing B) :
    P (chain A B n d) = chain A B n ⟨P d.val,hd⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,chain,hb,ha,ih]

include hp hq ha hb in
theorem rest_stable (y : rest A B) : Q y.val ∈ rest A B := by
  apply (mem_rest A B _).mpr
  intro n d
  rw [hq,ha,chain_stable A B P Q ha hb n d (missing_stable B P Q hp hb d)]
  exact (mem_rest A B _).mp y.property _ _

include hp hq ha hb in
theorem intertwines [CompleteSpace E] [CompleteSpace F] (U : E ≃ₗᵢ[𝕜] F)
    (hu : ∀ i, U (left A B i) = right A B i) (x : E) :
    U (P x) = Q (U x) := by
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap
  let L := V.comp P - Q.comp V
  have hh : ⊤ ≤ LinearMap.ker L.toLinearMap := by
    rw [← show (Submodule.span 𝕜 (Set.range (left A B))).topologicalClosure = ⊤
      from left_total A B]
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change U (P (left A B i)) - Q (U (left A B i)) = 0
    rw [hu,sub_eq_zero]
    cases i with
    | inl i =>
      change U (P (chain A B i.1 i.2)) = Q (A (chain A B i.1 i.2))
      have hd := missing_stable B P Q hp hb i.2
      rw [ha,chain_stable A B P Q ha hb _ _ hd]
      exact hu (.inl (i.1,⟨_,hd⟩))
    | inr i =>
      change U (P (B i.val)) = Q i.val
      rw [hb]
      exact hu (.inr ⟨_,rest_stable A B P Q hp hq ha hb i⟩)
  exact sub_eq_zero.mp (hh (show x ∈ (⊤ : Submodule 𝕜 E) from trivial))

end OperatorPhaseRetrieval.Three.Absorption

end
