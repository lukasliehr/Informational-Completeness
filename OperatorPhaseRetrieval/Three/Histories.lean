import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.LinearCombination
import OperatorPhaseRetrieval.Three.Density

/-! Division of deterministic energy and density of last-increment products. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

structure CutFamily (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T] where
  cut : ℝ → Submodule ℝ T
  proj : ∀ t, (cut t).HasOrthogonalProjection
  mono : Monotone cut
  zero : cut 0 = ⊥
  one : cut 1 = ⊤
  cont : ∀ x : T, ContinuousOn (fun t => ‖(cut t).starProjection x‖ ^ 2) (Set.Icc 0 1)

attribute [instance] CutFamily.proj
namespace CutFamily
variable (A : CutFamily T)

def part (x : T) (s : ℝ) : T := (A.cut s).starProjection x

theorem mem_part (x : T) (s : ℝ) : A.part x s ∈ A.cut s :=
  ((A.cut s).orthogonalProjectionOnto x).property

theorem diff_mem (x : T) {s t : ℝ} (h : s ≤ t) :
    A.part x t - A.part x s ∈ (A.cut s)ᗮ := by
  have ha : x - A.part x s ∈ (A.cut s)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hb : x - A.part x t ∈ (A.cut t)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  simpa using (A.cut s)ᗮ.sub_mem ha (Submodule.orthogonal_le (A.mono h) hb)

theorem diff_energy (x : T) {s t : ℝ} (h : s ≤ t) :
    ‖A.part x t - A.part x s‖^2 = ‖A.part x t‖^2 - ‖A.part x s‖^2 := by
  have ho := (A.cut s).inner_right_of_mem_orthogonal (A.mem_part x s) (A.diff_mem x h)
  have he := norm_add_sq_real (A.part x s) (A.part x t - A.part x s)
  rw [ho, add_sub_cancel] at he
  linarith

theorem part_zero (x : T) : A.part x 0 = 0 := by
  have h := A.mem_part x 0
  rwa [A.zero, Submodule.mem_bot] at h

theorem part_one (x : T) : A.part x 1 = x := by
  have h : x - A.part x 1 ∈ (A.cut 1)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  rw [A.one, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h
  exact (sub_eq_zero.mp h).symm

theorem partition (x : T) (n : ℕ) (hn : 0 < n) :
    ∃ (u : ℕ → T) (t : ℕ → ℝ),
      (∀ i < n, u i ∈ (A.cut (t i))ᗮ) ∧
      (∀ i j, i < j → j ≤ n → u i ∈ A.cut (t j)) ∧
      (∑ i : Fin n, u i.val) = x ∧
      ∀ i < n, ‖u i‖ ^ 2 = ‖x‖^2 / (n:ℝ) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => 0, fun _ => 0, by simp⟩
  let a := ‖x‖^2 / (n:ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := div_pos (pow_pos (norm_pos_iff.mpr hx) _) hn'
  have he : (n:ℝ)*a = ‖x‖^2 := mul_div_cancel₀ _ hn'.ne'
  have hs (i : ℕ) : ∃ t ∈ Set.Icc (0:ℝ) 1, i ≤ n →
      ‖A.part x t‖^2 = (i:ℝ)*a := by
    by_cases h : i ≤ n
    · have hcont : ContinuousOn (fun t => ‖A.part x t‖ ^ 2) (Set.Icc 0 1) := A.cont x
      have hh : (i:ℝ)*a ∈ Set.Icc (‖A.part x 0‖^2) (‖A.part x 1‖^2) := by
        rw [A.part_zero, A.part_one, norm_zero, zero_pow (by decide : 2 ≠ 0), ← he]
        exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast h) ha.le⟩
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one hcont hh
      exact ⟨t,ht,fun _ => ht'⟩
    · exact ⟨0,⟨le_rfl, zero_le_one⟩,fun h' => (h h').elim⟩
  choose t ht ht' using hs
  have hmono (i j : ℕ) (h : i < j) (hj : j ≤ n) : t i ≤ t j := by
    by_contra! hji
    have hpos := (A.diff_energy x hji.le) ▸ sq_nonneg (‖A.part x (t i) - A.part x (t j)‖)
    rw [ht' i (h.le.trans hj), ht' j hj] at hpos
    exact (not_le_of_gt (mul_lt_mul_of_pos_right (show (i:ℝ) < j by exact_mod_cast h) ha))
      (sub_nonneg.mp hpos)
  have hz : A.part x (t 0) = 0 := by
    have h := ht' 0 (Nat.zero_le n)
    simpa using h
  have htend : A.part x (t n) = x := by
    have h := A.diff_energy x (ht n).2
    rw [A.part_one, ht' n le_rfl, he, sub_self] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm
  let u := fun i => A.part x (t (i+1)) - A.part x (t i)
  refine ⟨u,t,?_,?_,?_,?_⟩
  · exact fun i hi => A.diff_mem x (hmono i (i+1) (Nat.lt_succ_self _) hi)
  · intro i j hij hj
    have hh : t (i+1) ≤ t j := by
      rcases (show i+1 ≤ j from hij).eq_or_lt with h|h
      · rw [h]
      · exact hmono _ _ h hj
    exact (A.cut (t j)).sub_mem (A.mono hh (A.mem_part x _))
      (A.mono (hmono i j hij hj) (A.mem_part x _))
  · rw [Fin.sum_univ_eq_sum_range u]
    exact (Finset.sum_range_sub (fun i => A.part x (t i)) n).trans (by rw [htend,hz,sub_zero])
  · intro i hi
    dsimp [u]
    rw [A.diff_energy x (hmono _ _ (Nat.lt_succ_self _) hi),ht' _ hi,ht' _ hi.le]
    push_cast
    change ((i:ℝ)+1)*a-i*a = a
    ring

end CutFamily
end OperatorPhaseRetrieval.Three

end

/-! The constant and the ordered words span the entire scalar L² of the product. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) (A : CutFamily T)
local notation "C2" => Lp ℂ 2 normalProduct

def vacuum : C2 := (memLp_const (μ := normalProduct) (p := 2) (1 : ℂ)).toLp _

theorem vacuum_ae : (vacuum : Paths → ℂ) =ᵐ[normalProduct] fun _ => 1 :=
  MemLp.coeFn_toLp _

structure LastWord where
  time : ℝ
  last : T
  past : C2
  future : last ∈ (A.cut time)ᗮ
  before : W.Based (A.cut time) past

def value (w : W.LastWord A) : C2 :=
  pastProduct (W.letter w.last) w.past (w.before.indep (W.letter_based w.future)).symm

def allWords : Option (W.LastWord A) → C2
  | none => vacuum
  | some w => W.value A w

theorem based_step {U : Submodule ℝ T} {x : T} (hx : x ∈ U) :
    W.Based U (fun ω => stepFactor (W.G x ω)) := by
  refine ⟨fun z => stepFactor (z ⟨x,hx⟩), ?_, EventuallyEq.rfl⟩
  unfold stepFactor
  fun_prop

theorem finite_products (M : Submodule ℂ C2) (h₀ : vacuum ∈ M)
    (hstep : ∀ w : W.LastWord A, w.past ∈ M → W.value A w ∈ M) (u : ℕ → T) (t : ℕ → ℝ) (n : ℕ)
    (hu : ∀ i < n, u i ∈ (A.cut (t i))ᗮ)
    (ho : ∀ i j, i < j → j ≤ n → u i ∈ A.cut (t j)) :
    ∃ p ∈ M, (p : Paths → ℂ) =ᵐ[normalProduct]
      (fun ω => ∏ i ∈ Finset.range n, stepFactor (W.G (u i) ω)) := by
  induction n with
  | zero =>
    refine ⟨vacuum,h₀,?_⟩
    simpa using vacuum_ae
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih (fun i hi => hu i (by omega)) (fun i j h h' => ho i j h (by omega))
    have hb : W.Based (A.cut (t n)) p := by
      apply Based.congr _ he.symm
      generalize hI : Finset.range n = s
      have hh : ∀ i ∈ s, u i ∈ A.cut (t n) := by
        intro i hi
        rw [← hI] at hi
        exact ho i n (Finset.mem_range.mp hi) (by omega)
      clear hI
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact ⟨fun _ => 1, measurable_const, EventuallyEq.rfl⟩
      | @insert a s ha ih' =>
        simp only [Finset.prod_insert ha]
        exact (W.based_step (hh a (Finset.mem_insert_self _ _))).mul
          (ih' (fun i hi => hh i (Finset.mem_insert_of_mem hi)))
    let z : W.LastWord A := ⟨t n, u n, p, hu n (by omega), hb⟩
    have hz : W.value A z ∈ M := hstep z hp
    have hv : (W.value A z : Paths → ℂ) =ᵐ[normalProduct]
        fun ω => W.letter (u n) ω * p ω := product_ae _
    refine ⟨p + Complex.I • W.value A z, M.add_mem hp (M.smul_mem _ hz),?_⟩
    filter_upwards [Lp.coeFn_add p (Complex.I • W.value A z),
      Lp.coeFn_smul Complex.I (W.value A z), hv, W.letter_ae (u n), he] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, h₅, Finset.prod_range_succ]
    unfold stepFactor
    ring

theorem word_induction (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i)
    (M : Submodule ℂ C2) (hc : IsClosed (M : Set C2)) (h₀ : vacuum ∈ M)
    (hstep : ∀ w : W.LastWord A, w.past ∈ M → W.value A w ∈ M) : M = ⊤ := by
  apply W.dense_of_products b hb M hc
  intro x n hn
  obtain ⟨u,t,hu,ho,hs,hv⟩ := A.partition x n hn
  obtain ⟨p,hp,he⟩ := W.finite_products A M h₀ hstep u t n hu ho
  refine ⟨fun i => u i.val, ?_,hs,fun i => hv i i.isLt,p,hp,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact (A.cut (t j)).inner_right_of_mem_orthogonal (ho i j h j.isLt.le) (hu j j.isLt)
    · exact (A.cut (t i)).inner_left_of_mem_orthogonal (ho j i h i.isLt.le) (hu i i.isLt)
  · refine he.trans (Eventually.of_forall fun ω => ?_)
    exact (Fin.prod_univ_eq_prod_range (fun i => stepFactor (W.G (u i) ω)) n).symm

theorem words_total (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i) :
    Total ℂ (W.allWords A) :=
  W.word_induction A b hb (generated (W.allWords A)) isClosed_closure
    (generator (W.allWords A) none).property
    (fun w _ => (generator (W.allWords A) (some w)).property)

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! A representation of the full scalar Gaussian space by the constant and ordered tensors. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) (A : CutFamily T)
local notation "C2" => Lp ℂ 2 normalProduct

theorem word_inner (w v : W.LastWord A) :
    ⟪W.value A w,W.value A v⟫_ℂ =
    ⟪W.letter w.last,W.letter v.last⟫_ℂ * ⟪w.past,v.past⟫_ℂ := by
  obtain ⟨hi,U,hU⟩ := W.last_increment A.cut A.mono
    (fun z : W.LastWord A => z.time) (fun z => z.last) (fun z => z.past)
    (fun z => z.future) (fun z => z.before)
  let t (z : W.LastWord A) := tens (W.letter z.last) z.past
  have he := U.inner_map_map (generator t w) (generator t v)
  rw [hU,hU] at he
  exact he.trans (tens_inner _ _ _ _)

theorem word_centered (w : W.LastWord A) : ⟪vacuum,W.value A w⟫_ℂ = 0 := by
  have hi := (w.before.indep (W.letter_based w.future)).symm
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ ω, W.letter w.last ω * w.past ω ∂normalProduct := by
      apply integral_congr_ae
      have hh : (W.value A w : Paths → ℂ) =ᵐ[normalProduct]
          fun ω => W.letter w.last ω * w.past ω := product_ae hi
      filter_upwards [hh,vacuum_ae] with ω ho hv
      simp only [ho,hv,RCLike.inner_apply,map_one,mul_one]
    _ = 0 := by
      rw [hi.integral_fun_mul_eq_mul_integral (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _), W.letter_mean, zero_mul]

theorem vacuum_inner : ⟪vacuum,vacuum⟫_ℂ = 1 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _ω : Paths, (1:ℂ) ∂normalProduct := by
      apply integral_congr_ae
      filter_upwards [vacuum_ae] with ω h
      rw [h,RCLike.inner_apply,map_one,one_mul]
    _ = 1 := by simp

def coefficient : Option (W.LastWord A) → WithLp 2 (ℂ × HT C2 C2)
  | none => WithLp.toLp 2 (1,0)
  | some w => WithLp.toLp 2 (0,tens (W.letter w.last) w.past)

theorem ordered_gram (x y : Option (W.LastWord A)) :
    ⟪W.coefficient A x,W.coefficient A y⟫_ℂ = ⟪W.allWords A x,W.allWords A y⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  cases x <;> cases y
  · change ⟪(1:ℂ),1⟫_ℂ + ⟪(0:HT C2 C2),0⟫_ℂ = ⟪vacuum,vacuum⟫_ℂ
    rw [vacuum_inner]; simp
  · simp [coefficient, allWords, word_centered]
  · simp [coefficient, allWords]
    rw [← inner_conj_symm, W.word_centered, map_zero]
  · simp [coefficient, allWords, word_inner, tens_inner]

abbrev ArraySpace := generated (W.coefficient A)

/-- For every continuous resolution of the identity on the label space, the last
letter isometry with the constant adjoined is onto the whole product L². -/
theorem representation (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i) :
    ∃ U : W.ArraySpace A ≃ₗᵢ[ℂ] C2,
      ∀ w, U (generator (W.coefficient A) w) = W.allWords A w := by
  apply unitary_of_total _ _ (generator_total _) (W.words_total A b hb)
  intro x y
  exact W.ordered_gram A x y

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Pairing an arbitrary array with a deterministic label and an L² prefix. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem norm_tens (x : E) (y : F) : ‖tens x y‖ = ‖x‖ * ‖y‖ := by
  rw [tens,Completion.norm_coe,TensorProduct.norm_tmul]

def insertLeft (x : E) : F →L[ℂ] HT E F :=
  LinearMap.mkContinuous
    { toFun := tens x
      map_add' := by intro a b; rw [tens,TensorProduct.tmul_add,Completion.coe_add]; rfl
      map_smul' := by
        intro c a
        simp only [tens,TensorProduct.tmul_smul,Completion.coe_smul,RingHom.id_apply] }
    ‖x‖ (fun y => (norm_tens x y).le)

variable [CompleteSpace F]

def contract (x : E) : HT E F →L[ℂ] F := ContinuousLinearMap.adjoint (insertLeft x)

theorem contract_inner (x : E) (y : F) (z : HT E F) :
    ⟪y,contract x z⟫_ℂ = ⟪tens x y,z⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (insertLeft x) _ _

theorem contract_tens (x x' : E) (y : F) :
    contract x (tens x' y) = ⟪x,x'⟫_ℂ • y := by
  apply ext_inner_left ℂ
  intro v
  rw [contract_inner,tens_inner,inner_smul_right]

theorem contract_norm (x : E) (z : HT E F) : ‖contract x z‖ ≤ ‖x‖ * ‖z‖ := by
  refine ((contract x).le_opNorm z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [contract,ContinuousLinearMap.adjoint.norm_map]
  exact (insertLeft x).opNorm_le_bound (norm_nonneg x) (fun y => (norm_tens x y).le)

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

structure Realization (W : WhiteNoise T) (A : CutFamily T) where
  U : W.ArraySpace A ≃ₗᵢ[ℂ] C2
  action : ∀ w, U (generator (W.coefficient A) w) = W.allWords A w

namespace Realization
variable (I : W.Realization A)

def coeff (z : C2) : HT C2 C2 := (I.U.symm z).val.snd

theorem norm_coeff (z : C2) : ‖I.coeff z‖ ≤ ‖z‖ :=
  (WithLp.norm_snd_le _ (I.U.symm z).val).trans (I.U.symm.norm_map z).le

theorem coeff_word (w : W.LastWord A) :
    I.coeff (W.value A w) = tens (W.letter w.last) w.past := by
  change I.coeff (W.allWords A (some w)) = _
  rw [← I.action, coeff,I.U.symm_apply_apply]
  rfl

theorem pair_past (w : W.LastWord A) (z : C2) :
    ⟪W.value A w,z⟫_ℂ = ⟪w.past,contract (W.letter w.last) (I.coeff z)⟫_ℂ := by
  rw [contract_inner]
  change ⟪W.allWords A (some w),z⟫_ℂ = _
  rw [← I.action, ← I.U.symm.inner_map_map, I.U.symm_apply_apply]
  change ⟪W.coefficient A (some w),(I.U.symm z).val⟫_ℂ = _
  simp [WithLp.prod_inner_apply,coefficient,coeff]

end Realization
end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! Equivalence of the pastPart defined by measurable functions of the Gaussian
family and the closed history space used for conditional expectations. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) (A : Submodule ℝ T)
local notation "C2" => Lp ℂ 2 normalProduct

abbrev history : MeasurableSpace Paths := MeasurableSpace.comap (W.read A) inferInstance

theorem history_le : W.history A ≤ (inferInstance : MeasurableSpace Paths) :=
  Measurable.comap_le (measurable_pi_lambda _ fun x => (Lp.stronglyMeasurable (W.G x.val)).measurable)

def past : Submodule ℂ C2 := lpMeas ℂ ℂ (W.history A) 2 normalProduct

instance completePast : CompleteSpace (W.past A) := by
  have : Fact (W.history A ≤ (inferInstance : MeasurableSpace Paths)) := ⟨W.history_le A⟩
  unfold past
  infer_instance

theorem mem_past (z : C2) : z ∈ W.past A ↔ W.Based A z := by
  rw [past,mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro h
    obtain ⟨φ,hφ,he⟩ := h.stronglyMeasurable_mk.measurable.exists_eq_measurable_comp
      (f := W.read A)
    exact ⟨φ,hφ,he ▸ h.ae_eq_mk.symm⟩
  · rintro ⟨φ,hφ,he⟩
    have hm : Measurable[W.history A] (W.read A) := Measurable.of_comap_le le_rfl
    exact ⟨_,(hφ.comp hm).stronglyMeasurable,he.symm⟩

theorem vacuum_past : vacuum ∈ W.past A :=
  (W.mem_past A _).mpr ⟨fun _ => 1, measurable_const,vacuum_ae.symm⟩

theorem past_mono {A B : Submodule ℝ T} (h : A ≤ B) : W.past A ≤ W.past B :=
  fun x hx => (W.mem_past B x).mpr (((W.mem_past A x).mp hx).mono h)

def pastPart (z : C2) : C2 := (W.past A).starProjection z

theorem prefix_based (z : C2) : W.Based A (W.pastPart A z) :=
  (W.mem_past A _).mp ((W.past A).orthogonalProjectionOnto z).property

theorem prefix_inner (z y : C2) (hy : W.Based A y) :
    ⟪y,W.pastPart A z⟫_ℂ = ⟪y,z⟫_ℂ := by
  have h := (W.past A).inner_right_of_mem_orthogonal ((W.mem_past A _).mpr hy)
    (Submodule.sub_starProjection_mem_orthogonal z)
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

theorem prefix_diff {A B : Submodule ℝ T} (h : A ≤ B) (z : C2) :
    W.pastPart B z - W.pastPart A z ∈ (W.past A)ᗮ := by
  intro y hy
  have hy' := (W.mem_past A _).mp hy
  rw [inner_sub_right,W.prefix_inner B z y (hy'.mono h),W.prefix_inner A z y hy',sub_self]

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! Conditional expectation on a word is restriction of its last deterministic letter. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem value_ae (w : W.LastWord A) :
    (W.value A w : Paths → ℂ) =ᵐ[normalProduct] fun ω => W.letter w.last ω * w.past ω :=
  product_ae _

theorem value_past (w : W.LastWord A) {t : ℝ} (h : w.time ≤ t) (hx : w.last ∈ A.cut t) :
    W.value A w ∈ W.past (A.cut t) :=
  (W.mem_past _ _).mpr (((W.letter_based hx).mul (w.before.mono (A.mono h))).congr
    (value_ae w).symm)

theorem value_future (w : W.LastWord A) {t : ℝ} (h : t ≤ w.time) :
    W.value A w ∈ (W.past (A.cut t))ᗮ := by
  intro y hy
  have hb := ((W.mem_past _ _).mp hy).mono (A.mono h)
  exact past_orthogonal _ _ _ _ (W.letter_mean _) (((hb.inner w.before).indep
    (W.letter_based w.future)).symm)

namespace LastWord

def stop (w : W.LastWord A) (t : ℝ) : W.LastWord A where
  time := w.time
  last := A.part w.last t
  past := w.past
  future := by
    rcases le_total t w.time with h|h
    · have h0 := Submodule.orthogonal_le (A.mono h) w.future
      rw [CutFamily.part,(A.cut t).starProjection_apply_eq_zero_iff.mpr h0]
      exact zero_mem _
    · have hh := A.diff_mem w.last h
      rw [CutFamily.part, CutFamily.part,
        (A.cut w.time).starProjection_apply_eq_zero_iff.mpr w.future,sub_zero] at hh
      exact hh
  before := w.before

def after (w : W.LastWord A) (t : ℝ) (h : w.time ≤ t) : W.LastWord A where
  time := t
  last := w.last - A.part w.last t
  past := w.past
  future := Submodule.sub_starProjection_mem_orthogonal _
  before := w.before.mono (A.mono h)

theorem stop_add_after (w : W.LastWord A) (t : ℝ) (h : w.time ≤ t) :
    W.value A (w.stop t) + W.value A (w.after t h) = W.value A w := by
  have he : W.letter w.last = W.letter (w.stop t).last + W.letter (w.after t h).last := by
    rw [← W.letter_add]
    simp [stop,after]
  exact (split_product _ _ _ _ _ _ _ he).symm

theorem pastPart_value (w : W.LastWord A) (t : ℝ) :
    W.pastPart (A.cut t) (W.value A w) = W.value A (w.stop t) := by
  rcases le_total w.time t with h|h
  · apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact value_past _ h (A.mem_part _ _)
    · rw [← w.stop_add_after t h, add_sub_cancel_left]
      exact value_future _ le_rfl
  · rw [pastPart, (W.past (A.cut t)).starProjection_apply_eq_zero_iff.mpr (value_future w h)]
    have h0 := Submodule.orthogonal_le (A.mono h) w.future
    apply Lp.ext
    filter_upwards [value_ae (w.stop t), W.letter_ae (w.stop t).last,
      Lp.coeFn_zero ℂ 2 normalProduct,Lp.coeFn_zero ℝ 2 normalProduct] with ω hw hl hz hr
    rw [hw,hl,hz]
    simp only [stop,CutFamily.part,(A.cut t).starProjection_apply_eq_zero_iff.mpr h0,
      map_zero, hr,Pi.zero_apply,Complex.ofReal_zero,zero_mul]

end LastWord
end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! The cutoff rule for general arrays, expressed by all partial inner products. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise.Realization
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

variable (I : W.Realization A)

def coeffL : C2 →L[ℂ] HT C2 C2 :=
  (WithLp.sndL 2 ℂ ℂ (HT C2 C2)).comp
    ((W.ArraySpace A).subtypeL.comp I.U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem coeff_vacuum : I.coeff vacuum = 0 := by
  change I.coeff (W.allWords A none) = _
  rw [← I.action, coeff,I.U.symm_apply_apply]
  rfl

include I in
theorem ext_words {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f g : C2 →L[ℂ] E)
    (h₀ : f vacuum = g vacuum)
    (h : ∀ w : W.LastWord A, f (W.value A w) = g (W.value A w)) (z : C2) : f z = g z := by
  let L := (f - g).comp I.U.toContinuousLinearEquiv.toContinuousLinearMap
  have ht : ⊤ ≤ LinearMap.ker L.toLinearMap := by
    rw [← show (Submodule.span ℂ (Set.range (generator (W.coefficient A)))).topologicalClosure =
      ⊤ from generator_total _]
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (I.U _) - g (I.U _) = 0
    rw [I.action,sub_eq_zero]
    cases i with
    | none => exact h₀
    | some w => exact h w
  have hz : f (I.U (I.U.symm z)) - g (I.U (I.U.symm z)) = 0 :=
    ht (show I.U.symm z ∈ (⊤ : Submodule ℂ (W.ArraySpace A)) from trivial)
  rwa [I.U.apply_symm_apply,sub_eq_zero] at hz

theorem contract_cut (t : ℝ) (x : T) (z : C2) :
    contract (W.letter x) (I.coeff (W.pastPart (A.cut t) z)) =
      contract (W.letter (A.part x t)) (I.coeff z) := by
  let f := (contract (W.letter x)).comp (I.coeffL.comp (W.past (A.cut t)).starProjection)
  let g := (contract (W.letter (A.part x t))).comp I.coeffL
  refine I.ext_words f g ?_ ?_ z
  · change contract _ (I.coeff ((W.past (A.cut t)).starProjection vacuum)) =
      contract _ (I.coeff vacuum)
    rw [Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _), I.coeff_vacuum,
      map_zero,map_zero]
  · intro w
    change contract (W.letter x) (I.coeff (W.pastPart (A.cut t) (W.value A w))) =
      contract (W.letter (A.part x t)) (I.coeff (W.value A w))
    rw [w.pastPart_value, I.coeff_word, I.coeff_word, contract_tens, contract_tens,
      W.letter_inner, W.letter_inner, CutFamily.part,
      (A.cut t).inner_starProjection_left_eq_right]
    rfl

end OperatorPhaseRetrieval.Three.WhiteNoise.Realization

end
