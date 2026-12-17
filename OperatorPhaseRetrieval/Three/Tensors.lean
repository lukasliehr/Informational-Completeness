import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.LinearMapCompletion
import OperatorPhaseRetrieval.Three.Histories

/-! Two-column duality. All tests are Hilbert contractions and all pairings are scalars. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

structure Contraction (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  map : E →L[ℂ] F
  bound : ∀ x, ‖map x‖ ≤ ‖x‖

instance : Inhabited (Contraction E F) := ⟨0,fun _ => by simp⟩

def Contraction.comp (B : Contraction F G) (A : Contraction E F) : Contraction E G :=
  ⟨B.map.comp A.map,fun x => (B.bound _).trans (A.bound x)⟩

theorem contract_of_gram [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (u : ι → E) (v : ι → F) (h : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪v i,v j⟫_ℂ) :
    ∃ C : Contraction E F, ∀ i, C.map (u i) = v i := by
  obtain ⟨U,hU⟩ := unitary_of_total (generator u) (generator v)
    (generator_total _) (generator_total _) h
  let L : E →L[ℂ] F := (generated v).subtypeL.comp
    (U.toContinuousLinearEquiv.toContinuousLinearMap.comp (generated u).orthogonalProjectionOnto)
  have he (x : E) : ‖L x‖ ≤ ‖x‖ := by
    change ‖U ((generated u).orthogonalProjectionOnto x)‖ ≤ ‖x‖
    rw [U.norm_map]
    exact (generated u).norm_orthogonalProjectionOnto_apply_le _
  refine ⟨⟨L,he⟩,fun i => ?_⟩
  change (U ((generated u).orthogonalProjectionOnto (generator u i))).val = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,hU]
  rfl

def determinantTest (x y : E) (v w : F) (C : Contraction E F) : ℂ :=
  ⟪v,C.map y⟫_ℂ - ⟪w,C.map x⟫_ℂ

theorem determinant_bound (x y : E) (v w : F) (C : Contraction E F) :
    ‖determinantTest x y v w C‖ ≤ ‖v‖*‖y‖ + ‖w‖*‖x‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (C.bound _) (norm_nonneg _))
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (C.bound _) (norm_nonneg _))

def dual (x y : E) (v w : F) : ℝ := ⨆ C, ‖determinantTest x y v w C‖

theorem le_dual (x y : E) (v w : F) (C : Contraction E F) :
    ‖determinantTest x y v w C‖ ≤ dual x y v w :=
  le_ciSup (show BddAbove (Set.range fun C => ‖determinantTest x y v w C‖) from
    ⟨_,Set.forall_mem_range.mpr (determinant_bound x y v w)⟩) C

theorem dual_le (x y : E) (v w : F) {b : ℝ}
    (h : ∀ C, ‖determinantTest x y v w C‖ ≤ b) : dual x y v w ≤ b :=
  ciSup_le h

theorem dual_upper (x y : E) (v w : F) :
    dual x y v w ≤ ‖v‖*‖y‖ + ‖w‖*‖x‖ :=
  dual_le x y v w (determinant_bound x y v w)

theorem dual_nonneg (x y : E) (v w : F) : 0 ≤ dual x y v w :=
  (norm_nonneg _).trans (le_dual x y v w default)

theorem dual_shear (x y : E) (v w : F) (a : ℝ) :
    dual x (y - (a:ℂ) • x) v (w - (a:ℂ) • v) = dual x y v w := by
  have he (C : Contraction E F) : determinantTest x (y - (a:ℂ) • x) v (w - (a:ℂ) • v) C =
      determinantTest x y v w C := by
    rw [determinantTest,determinantTest,map_sub,map_smul,inner_sub_right,inner_sub_left,
      inner_smul_left,inner_smul_right]
    simp
  simp only [dual,he]

end OperatorPhaseRetrieval.Three

end

/-! The dual expression depends only on the two complex Grams. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Contraction.adj [CompleteSpace E] [CompleteSpace F] (C : Contraction E F) :
    Contraction F E where
  map := ContinuousLinearMap.adjoint C.map
  bound := by
    intro x
    have hc : ‖C.map‖ ≤ 1 := C.map.opNorm_le_bound zero_le_one
      (fun z => (C.bound z).trans_eq (one_mul _).symm)
    refine ((ContinuousLinearMap.adjoint C.map).le_opNorm x).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem dual_contract [CompleteSpace F] [CompleteSpace H]
    (P : Contraction E G) (Q : Contraction F H) (x y : E) (v w : F) :
    dual (P.map x) (P.map y) (Q.map v) (Q.map w) ≤ dual x y v w := by
  apply dual_le
  intro C
  have he : determinantTest x y v w (Q.adj.comp (C.comp P)) =
      determinantTest (P.map x) (P.map y) (Q.map v) (Q.map w) C := by
    simp only [determinantTest,Contraction.comp,Contraction.adj,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [← he]
  exact le_dual _ _ _ _ _

def SamePair (x y : E) (u v : F) : Prop :=
  ‖x‖ = ‖u‖ ∧ ‖y‖ = ‖v‖ ∧ ⟪x,y⟫_ℂ = ⟪u,v⟫_ℂ

theorem SamePair.symm {x y : E} {u v : F} (h : SamePair x y u v) : SamePair u v x y :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem SamePair.matching [CompleteSpace E] [CompleteSpace F]
    {x y : E} {u v : F} (h : SamePair x y u v) :
    ∃ C : Contraction E F, C.map x = u ∧ C.map y = v := by
  let a : Bool → E := fun i => if i then y else x
  let b : Bool → F := fun i => if i then v else u
  have he : ⟪y,x⟫_ℂ = ⟪v,u⟫_ℂ := by rw [← inner_conj_symm y x,h.2.2,inner_conj_symm]
  have hg (i j : Bool) : ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ := by
    cases i <;> cases j <;> simp [a,b,inner_self_eq_norm_sq_to_K,h.1,h.2.1,h.2.2,he]
  obtain ⟨C,hC⟩ := contract_of_gram a b hg
  exact ⟨C,hC false,hC true⟩

theorem dual_congr [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
    {x y : E} {v w : F} {x' y' : G} {v' w' : H}
    (h : SamePair x y x' y') (g : SamePair v w v' w') :
    dual x y v w = dual x' y' v' w' := by
  apply le_antisymm
  · obtain ⟨P,rfl,rfl⟩ := h.symm.matching
    obtain ⟨Q,rfl,rfl⟩ := g.symm.matching
    exact dual_contract P Q _ _ _ _
  · obtain ⟨P,rfl,rfl⟩ := h.matching
    obtain ⟨Q,rfl,rfl⟩ := g.matching
    exact dual_contract P Q _ _ _ _

end OperatorPhaseRetrieval.Three

end

/-! A contraction on labels acts contractively on completed arrays. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Contraction

theorem norm_map (C : Contraction E F) : ‖C.map‖ ≤ 1 :=
  C.map.opNorm_le_bound zero_le_one (fun x => (C.bound x).trans_eq (one_mul _).symm)

def compHT (P : Contraction E F) (Q : Contraction G H) :
    Contraction (HT E G) (HT F H) where
  map := (TensorProduct.mapL P.map Q.map).completion
  bound := by
    let L := TensorProduct.mapL P.map Q.map
    have hL : ‖L‖ ≤ 1 := (TensorProduct.norm_mapL_le P.map Q.map).trans
      ((mul_le_mul P.norm_map Q.norm_map (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    intro z
    refine Completion.induction_on z (isClosed_le L.completion.continuous.norm continuous_norm) ?_
    intro u
    rw [ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

theorem compHT_tens (P : Contraction E F) (Q : Contraction G H) (x : E) (y : G) :
    (P.compHT Q).map (tens x y) = tens (P.map x) (Q.map y) := by
  simp [compHT,tens]

def ident (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Contraction E E := ⟨ContinuousLinearMap.id ℂ E, fun _ => le_rfl⟩

end Contraction

theorem HT.induction {p : HT E F → Prop} (z : HT E F) (hc : IsClosed {u | p u})
    (hz : p 0) (ha : ∀ a b, p a → p b → p (a+b)) (ht : ∀ x y, p (tens x y)) :
    p z := by
  refine Completion.induction_on z hc ?_
  intro u
  induction u using TensorProduct.induction_on with
  | zero => rw [Completion.coe_zero]; exact hz
  | tmul x y => exact ht x y
  | add x y hx hy => rw [Completion.coe_add]; exact ha _ _ hx hy

end OperatorPhaseRetrieval.Three

end

/-! Orthogonal projection on the second factor of a completed Hilbert tensor. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open UniformSpace
open scoped InnerProductSpace

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev tensorPart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : Submodule ℂ F) := generated (fun z : E × M => tens z.1 z.2.val)

theorem tensorPart_tens (M : Submodule ℂ F) [M.HasOrthogonalProjection] (x : E) (y : F) :
    (tensorPart E M).starProjection (tens x y) = tens x (M.starProjection y) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (generator (fun z : E × M => tens z.1 z.2.val) (x,M.orthogonalProjectionOnto y)).property
  · let L := innerSL ℂ (tens x y - tens x (M.starProjection y))
    have hh : tensorPart E M ≤ LinearMap.ker L.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,b⟩,rfl⟩
      change ⟪tens x y - tens x (M.starProjection y),tens a b.val⟫_ℂ = 0
      rw [inner_sub_left,tens_inner,tens_inner,← mul_sub,← inner_sub_left,
        Submodule.starProjection_inner_eq_zero y b.val b.property,mul_zero]
    exact fun z hz => hh hz

theorem test_projection {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [CompleteSpace E] (U : G →L[ℂ] E) (hu : ∀ x, ‖U x‖ ≤ ‖x‖)
    (M : Submodule ℂ E) (N : Submodule ℂ G)
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (z : E) (f : G)
    (horth : ⟪M.starProjection z,U f-z⟫_ℂ = 0)
    (hmem : ContinuousLinearMap.adjoint U (M.starProjection z) ∈ N) :
    ‖M.starProjection z‖ ≤ ‖N.starProjection f‖ := by
  let v := M.starProjection z
  let w := ContinuousLinearMap.adjoint U v
  have he : ⟪v,v⟫_ℂ = ⟪w,N.starProjection f⟫_ℂ := by
    have hh := M.inner_right_of_mem_orthogonal (M.orthogonalProjectionOnto z).property
      (Submodule.sub_starProjection_mem_orthogonal z)
    have hk := N.inner_right_of_mem_orthogonal hmem (Submodule.sub_starProjection_mem_orthogonal f)
    rw [inner_sub_right,sub_eq_zero] at hk hh horth
    exact hh.symm.trans (horth.symm.trans
      ((ContinuousLinearMap.adjoint_inner_left U f v).symm.trans hk))
  have hU : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one
    (fun x => (hu _).trans_eq (one_mul _).symm)
  have hw : ‖w‖ ≤ ‖v‖ := by
    refine ((ContinuousLinearMap.adjoint U).le_opNorm v).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hU
  have h := (norm_inner_le_norm (𝕜 := ℂ) w (N.starProjection f)).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · rw [← hv]; exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ hv).mp (by linarith)

end OperatorPhaseRetrieval.Three

end

/-! A pair lower bound on earlier inputs remains valid after adjoining
two deterministic time-label coordinates. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem finite_expansion (z : E ⊗[ℂ] F) :
    ∃ (m : ℕ) (u : Fin m → E) (v : Fin m → F), Orthonormal ℂ u ∧
      z = ∑ i, u i ⊗ₜ[ℂ] v i := by
  classical
  obtain ⟨n,x,y,hz⟩ := TensorProduct.exists_sum_tmul_eq z
  let M := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  let m := Module.finrank ℂ M
  let b := stdOrthonormalBasis ℂ M
  let X (i : Fin n) : M := ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩
  let u (k : Fin m) : E := b k
  let c (i : Fin n) (k : Fin m) := b.repr (X i) k
  have he (i : Fin n) : ∑ k, c i k • u k = x i := by
    have hh := congrArg M.subtype (b.sum_repr (X i))
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh
  refine ⟨m,u,fun k => ∑ i, c i k • y i, ⟨b.orthonormal.1,b.orthonormal.2⟩,?_⟩
  rw [hz]
  simp only [TensorProduct.tmul_sum,TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => lhs; rw [← he i]
  simp only [TensorProduct.sum_tmul,← TensorProduct.smul_tmul']

theorem orthogonal_expansion_norm {m : ℕ} (u : Fin m → E) (v : Fin m → F)
    (hu : Orthonormal ℂ u) :
    ‖∑ i, u i ⊗ₜ[ℂ] v i‖ ^ 2 = ∑ i, ‖v i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,TensorProduct.inner_tmul,
    inner_self_eq_norm_sq_to_K,hu.1 i,RCLike.ofReal_one,one_pow,one_mul,inner_self_eq_norm_sq]
  intro j _ hj
  rw [TensorProduct.inner_tmul,hu.2 hj.symm,zero_mul]

theorem tensor_pair_lower (P : F →L[ℂ] G) (Q : F →L[ℂ] H) {c : ℝ}
    (h : ∀ x, c*‖x‖^2 ≤ ‖P x‖^2 + ‖Q x‖^2) (z : HT E F) :
    c*‖z‖^2 ≤ ‖(P.lTensor E).completion z‖^2 + ‖(Q.lTensor E).completion z‖^2 := by
  refine Completion.induction_on z
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (((P.lTensor E).completion.continuous.norm.pow 2).add
        ((Q.lTensor E).completion.continuous.norm.pow 2))) ?_
  intro w
  rw [ContinuousLinearMap.completion_apply_coe,ContinuousLinearMap.completion_apply_coe,
    Completion.norm_coe,Completion.norm_coe,Completion.norm_coe]
  obtain ⟨m,u,v,hu,rfl⟩ := finite_expansion w
  rw [map_sum,map_sum]
  simp only [ContinuousLinearMap.lTensor_tmul]
  rw [orthogonal_expansion_norm u v hu,orthogonal_expansion_norm u _ hu,
    orthogonal_expansion_norm u _ hu,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h _

end OperatorPhaseRetrieval.Three

end

/-! The fixed label packing disappears from all projected norm estimates. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def pack (P : E →ₗᵢ[ℂ] F) (U : G →L[ℂ] H) : HT E G →L[ℂ] HT F H :=
  (TensorProduct.mapL P.toContinuousLinearMap U).completion

theorem pack_tens (P : E →ₗᵢ[ℂ] F) (U : G →L[ℂ] H) (x : E) (y : G) :
    pack P U (tens x y) = tens (P x) (U y) := by
  simp [pack,tens]

theorem norm_pack (P : E →ₗᵢ[ℂ] F) (U : G →L[ℂ] H) (z : HT E G) :
    ‖pack P U z‖ = ‖(U.lTensor E).completion z‖ := by
  refine Completion.induction_on z (isClosed_eq (pack P U).continuous.norm
    (U.lTensor E).completion.continuous.norm) ?_
  intro x
  rw [pack,ContinuousLinearMap.completion_apply_coe,ContinuousLinearMap.completion_apply_coe,
    Completion.norm_coe,Completion.norm_coe]
  have he : TensorProduct.mapL P.toContinuousLinearMap U x = P.rTensor H (U.lTensor E x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y => rfl
  rw [he,LinearIsometry.norm_map]

theorem pack_low (P : E →ₗᵢ[ℂ] F) (U : G →L[ℂ] H) (M N : Submodule ℂ H)
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (z : HT E G) :
    pack P ((M.starProjection + N.starProjection).comp U) z =
      (tensorPart F M).starProjection (pack P U z) +
      (tensorPart F N).starProjection (pack P U z) := by
  refine HT.induction (p := fun z => pack P ((M.starProjection + N.starProjection).comp U) z =
    (tensorPart F M).starProjection (pack P U z) +
    (tensorPart F N).starProjection (pack P U z)) z (isClosed_eq
      (pack P ((M.starProjection + N.starProjection).comp U)).continuous
      (((tensorPart F M).starProjection.continuous.comp (pack P U).continuous).add
       ((tensorPart F N).starProjection.continuous.comp (pack P U).continuous))) ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb]
    abel
  · intro x y
    rw [pack_tens,pack_tens,tensorPart_tens,tensorPart_tens]
    change tens (P x) (M.starProjection (U y) + N.starProjection (U y)) = _
    rw [tens,TensorProduct.tmul_add,Completion.coe_add]
    rfl

theorem packed_lower (P : E →ₗᵢ[ℂ] F) (Q : E →ₗᵢ[ℂ] F)
    (U V : G →L[ℂ] H) (M N M' N' : Submodule ℂ H)
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    [M'.HasOrthogonalProjection] [N'.HasOrthogonalProjection] {c : ℝ}
    (h : ∀ x, c*‖x‖^2 ≤ ‖M.starProjection (U x) + N.starProjection (U x)‖^2 +
      ‖M'.starProjection (V x) + N'.starProjection (V x)‖^2)
    (z : HT E G) :
    c * ‖z‖^2 ≤
      ‖(tensorPart F M).starProjection (pack P U z) +
        (tensorPart F N).starProjection (pack P U z)‖^2 +
      ‖(tensorPart F M').starProjection (pack Q V z) +
        (tensorPart F N').starProjection (pack Q V z)‖^2 := by
  rw [← pack_low,← pack_low,norm_pack,norm_pack]
  exact tensor_pair_lower _ _ h z

end OperatorPhaseRetrieval.Three

end
