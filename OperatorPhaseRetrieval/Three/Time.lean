import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import OperatorPhaseRetrieval.Three.Histories

/-! The continuous time cuts on the space of deterministic real vector fields. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Set
open scoped InnerProductSpace

abbrev timeMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
abbrev TimeField (E : Type*) [NormedAddCommGroup E] := Lp E 2 timeMeasure

namespace TimeField
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def early (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t : ℝ) :
    Submodule ℝ (TimeField E) where
  carrier := {x | ∀ᵐ r ∂timeMeasure, t < r → x r = 0}
  zero_mem' := by
    change ∀ᵐ r ∂timeMeasure, t < r → (0 : TimeField E) r = 0
    filter_upwards [Lp.coeFn_zero E 2 timeMeasure] with r hr _
    exact hr
  add_mem' := by
    intro x y (hx : ∀ᵐ r ∂timeMeasure, t < r → x r = 0)
      (hy : ∀ᵐ r ∂timeMeasure, t < r → y r = 0)
    change ∀ᵐ r ∂timeMeasure, t < r → (x+y) r = 0
    filter_upwards [hx,hy,Lp.coeFn_add x y] with r hr hs he ht
    rw [he,Pi.add_apply,hr ht,hs ht,add_zero]
  smul_mem' := by
    intro c x (hx : ∀ᵐ r ∂timeMeasure, t < r → x r = 0)
    change ∀ᵐ r ∂timeMeasure, t < r → (c • x) r = 0
    filter_upwards [hx,Lp.coeFn_smul c x] with r hr he ht
    simp [he,hr ht]

def truncate (t : ℝ) (x : TimeField E) : TimeField E :=
  ((Lp.memLp x).indicator (measurableSet_Ioc (a := 0) (b := t))).toLp _

omit [InnerProductSpace ℝ E] in
theorem truncate_ae (t : ℝ) (x : TimeField E) :
    ⇑(truncate t x) =ᵐ[timeMeasure] (Ioc 0 t).indicator x :=
  MemLp.coeFn_toLp _

theorem truncate_mem (t : ℝ) (x : TimeField E) : truncate t x ∈ early E t := by
  change ∀ᵐ r ∂timeMeasure, t < r → truncate t x r = 0
  filter_upwards [truncate_ae t x] with r he ht
  rw [he,indicator_of_notMem (fun hr => ht.not_ge hr.2)]

theorem residual_mem (t : ℝ) (x : TimeField E) : x - truncate t x ∈ (early E t)ᗮ := by
  intro y (hy : ∀ᵐ r ∂timeMeasure, t < r → y r = 0)
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
    hy,truncate_ae t x,Lp.coeFn_sub x (truncate t x)] with r hr he ht hs
  rcases le_or_gt r t with h|h
  · rw [hs,Pi.sub_apply,ht,indicator_of_mem (show r ∈ Ioc 0 t from ⟨hr.1,h⟩),
      sub_self,inner_zero_right]
    rfl
  · simp [he h]

instance early_proj (t : ℝ) : (early E t).HasOrthogonalProjection :=
  ⟨fun x => ⟨_,truncate_mem t x, residual_mem t x⟩⟩

theorem proj_eq (t : ℝ) (x : TimeField E) : (early E t).starProjection x = truncate t x :=
  Submodule.eq_starProjection_of_mem_orthogonal (truncate_mem t x) (residual_mem t x)

theorem energy (t : ℝ) (ht : 0 ≤ t) (x : TimeField E) :
    ‖(early E t).starProjection x‖ ^ 2 = ∫ s in (0:ℝ)..t, ⟪x s,x s⟫_ℝ ∂timeMeasure := by
  rw [proj_eq, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le ht, ← integral_indicator (μ := timeMeasure) measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [truncate_ae t x] with s hs
  by_cases hm : s ∈ Ioc 0 t <;> simp [hs,hm]

def cuts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    CutFamily (TimeField E) where
  cut := early E
  proj := early_proj
  mono := by
    intro s t h x (hx : ∀ᵐ r ∂timeMeasure, s < r → x r = 0)
    exact hx.mono (fun _ hr ht => hr (h.trans_lt ht))
  zero := by
    apply bot_unique
    intro x (hx : ∀ᵐ r ∂timeMeasure, 0 < r → x r = 0)
    rw [Submodule.mem_bot]
    apply Lp.ext
    filter_upwards [hx,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      Lp.coeFn_zero E 2 timeMeasure] with r he hr hz
    exact (he hr.1).trans hz.symm
  one := by
    apply top_unique
    intro x _
    change ∀ᵐ r ∂timeMeasure, 1 < r → x r = 0
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr h
    exact (h.not_ge hr.2).elim
  cont := by
    intro x
    have hc := (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) x x).continuous_primitive 0
    exact hc.continuousOn.congr (fun t ht => energy t ht.1 x)

end TimeField
end OperatorPhaseRetrieval.Three

end

/-! Countable coordinates for the deterministic field space. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory TopologicalSpace Set
open scoped InnerProductSpace ENNReal

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem basis_nat_of_sequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {v : ℕ → E} (hv : Orthonormal ℝ v) :
    Nonempty (HilbertBasis ℕ ℝ E) := by
  obtain ⟨w,b,hw,_⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let f : ℕ → w := fun i => ⟨v i,hw (mem_range_self i)⟩
  have : Infinite w := Infinite.of_injective f
    (fun _ _ he => hv.linearIndependent.injective (congrArg Subtype.val he))
  have : Countable w := basis_countable b.orthonormal
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
  exact ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp,b.dense_span])⟩

instance timeProbability : IsProbabilityMeasure timeMeasure := by
  refine ⟨?_⟩
  rw [timeMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

theorem TimeField.basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {v : ℕ → E} (hv : Orthonormal ℝ v) :
    Nonempty (HilbertBasis ℕ ℝ (TimeField E)) := by
  refine basis_nat_of_sequence (v := fun i => Lp.const 2 timeMeasure (v i)) ?_
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _s : ℝ, ⟪v i,v j⟫_ℝ ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 timeMeasure (v i),
        Lp.coeFn_const 2 timeMeasure (v j)] with s hi hj
      rw [hi,hj]
      rfl
    _ = _ := by simp [hv i j]

abbrev Labels := Lp ℝ 2 normalProduct

end OperatorPhaseRetrieval.Three

end

/-! A passive label is a fixed isometric image of a deterministic pair.
The second field need not be rescaled to a variable interval. Unused labels
can be put in the orthogonal complement of the recursive images. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace TensorProduct ENNReal

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

structure TimePacking (A : CutFamily T) where
  send : T → T →L[ℝ] T
  gram : ∀ x y u v, ⟪send u x,send v y⟫_ℝ = ⟪x,y⟫_ℝ * ⟪u,v⟫_ℝ
  commute : ∀ t x u, A.part (send u x) t = send u (A.part x t)

abbrev Signal := TimeField Labels
abbrev clockCuts := TimeField.cuts Labels

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

namespace TimePacking

def fiber (J : (Labels ⊗[ℝ] Signal) →ₗᵢ[ℝ] Labels) (u : Signal) : Labels →L[ℝ] Labels :=
  LinearMap.mkContinuous
    {toFun := fun x => J (x ⊗ₜ[ℝ] u)
     map_add' := by intro x y; rw [TensorProduct.add_tmul,map_add]
     map_smul' := by
       intro c x; rw [RingHom.id_apply,← TensorProduct.smul_tmul',map_smul]}
    ‖u‖ (fun x => by
      change ‖J (x ⊗ₜ[ℝ] u)‖ ≤ _
      rw [J.norm_map,TensorProduct.norm_tmul,mul_comm])

theorem field_cut (L : Labels →L[ℝ] Labels) (x : Signal) (t : ℝ) :
    clockCuts.part (L.compLp x) t = L.compLp (clockCuts.part x t) := by
  change (TimeField.early Labels t).starProjection _ =
    L.compLp ((TimeField.early Labels t).starProjection x)
  rw [TimeField.proj_eq,TimeField.proj_eq]
  apply Lp.ext
  filter_upwards [TimeField.truncate_ae t (L.compLp x),L.coeFn_compLp (TimeField.truncate t x),
    TimeField.truncate_ae t x,L.coeFn_compLp x] with r hx h₁ h₂ h₃
  rw [hx,h₁,h₂]
  by_cases hr : r ∈ Set.Ioc 0 t
  · rw [Set.indicator_of_mem hr,Set.indicator_of_mem hr,h₃]
  · rw [Set.indicator_of_notMem hr,Set.indicator_of_notMem hr,map_zero]

theorem exists_packing : Nonempty (TimePacking clockCuts) := by
  have : SeparableSpace (Labels ⊗[ℝ] Signal) := tensor_separable
  obtain ⟨J⟩ := embedding_of_sequence (E := Labels ⊗[ℝ] Signal) coord_orthonormal
  refine ⟨⟨fun u => (fiber J u).compLpL 2 timeMeasure, ?_,
    fun t x u => field_cut (fiber J u) x t⟩⟩
  intro x y u v
  change ⟪(fiber J u).compLp x,(fiber J v).compLp y⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def (𝕜 := ℝ) x y,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(fiber J u).coeFn_compLp x,(fiber J v).coeFn_compLp y] with t hx hy
  rw [hx,hy]
  change ⟪J (x t ⊗ₜ[ℝ] u),J (y t ⊗ₜ[ℝ] v)⟫_ℝ = _
  rw [J.inner_map_map,TensorProduct.inner_tmul]

variable {A : CutFamily T} (p : TimePacking A)

theorem norm_send (x y : T) : ‖p.send y x‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,p.gram,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,mul_pow]

theorem past {x : T} {t : ℝ} (h : x ∈ A.cut t) (u : T) : p.send u x ∈ A.cut t := by
  apply Submodule.starProjection_eq_self_iff.mp
  exact (p.commute t x u).trans (congrArg (p.send u) (Submodule.starProjection_eq_self_iff.mpr h))

theorem future {x : T} {t : ℝ} (h : x ∈ (A.cut t)ᗮ) (u : T) :
    p.send u x ∈ (A.cut t)ᗮ := by
  apply (A.cut t).starProjection_apply_eq_zero_iff.mp
  rw [show (A.cut t).starProjection (p.send u x) = _ from p.commute t x u,CutFamily.part,
    (A.cut t).starProjection_apply_eq_zero_iff.mpr h,map_zero]

end TimePacking
end OperatorPhaseRetrieval.Three

end
