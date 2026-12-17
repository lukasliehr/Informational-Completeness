import OperatorPhaseRetrieval.Three.Coordinates

/-! The T row is the adjoint of insertion into its rotated source channel. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Model
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable (M : Model) (i : Fin 3)

def push (g : GroupIndex) (w : M.Entry) :=
  InputLabels.push M.D M.W i (PairIndex.symbol g w.index) w.past

def tr (g : GroupIndex) : C2 →L[ℂ] M.data :=
  (choice i g).a • M.take (g,false) + (choice i g).b • M.take (g,true)

theorem tr_apply (g : GroupIndex) (x : C2) : M.tr i g x = M.Trow i g x := rfl

theorem push_gram (g j : GroupIndex) (w z : M.Entry) :
    ⟪M.push i g w,M.push i j z⟫_ℂ =
    if g = j then ⟪M.basisEntry w,M.basisEntry z⟫_ℂ else 0 := by
  refine (InputLabels.push_gram M.D M.W i (PairIndex.symbol g w.index)
    (PairIndex.symbol j z.index) w.past z.past w.before z.before).trans ?_
  have he : ⟪M.basisEntry w,M.basisEntry z⟫_ℂ =
      ⟪M.label (0,false) w.index,M.label (0,false) z.index⟫_ℂ * ⟪w.past,z.past⟫_ℂ :=
    tens_inner _ _ _ _
  rw [he,M.label_gram]
  rcases g with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp only [PairIndex.symbol,Prod.mk.injEq]
  by_cases h : a = c <;> by_cases k : b = d <;> simp [h,k]

theorem tr_push (g j : GroupIndex) (z : M.Entry) :
    M.tr i g (M.push i j z) = if g = j then M.basisEntry z else 0 := by
  apply Total.eq_inner (generator_total M.entry)
  intro w
  refine (M.Trow_entry i g w _).trans ((M.push_gram i g j w z).trans ?_)
  split
  · rfl
  · exact (inner_zero_right _).symm

theorem push_perp_core (g : GroupIndex) (w : M.Entry) : M.push i g w ∈ M.coreᗮ := by
  intro z hz
  exact inner_eq_zero_symm.mp (InputLabels.seed_le M.D M.W i hz
    (PairIndex.symbol g w.index) w.past w.before)

theorem push_ext {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P Q : C2 →L[ℂ] F)
    (ht : ∀ x ∈ InputLabels.terminal M.D M.W i, P x = Q x)
    (hp : ∀ g w, P (M.push i g w) = Q (M.push i g w)) (x : C2) :
    P x = Q x := by
  let L := P-Q
  let S := LinearMap.ker L.toLinearMap
  have : CompleteSpace S := L.isClosed_ker.completeSpace_coe
  have he : Sᗮ ≤ InputLabels.terminal M.D M.W i := by
    intro z hz
    rintro ⟨⟨j,r,d⟩,s⟩ y hy
    let w : M.Entry := ⟨(d,s),y,hy⟩
    exact hz (M.push i (j,r) w) (sub_eq_zero.mpr (hp _ _))
  have hz : Sᗮ = ⊥ := by
    apply bot_unique
    intro z h
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (h z (sub_eq_zero.mpr (ht _ (he h))))
  have hx : x ∈ S := by rw [← S.orthogonal_orthogonal,hz,Submodule.bot_orthogonal_eq_top]; trivial
  exact sub_eq_zero.mp hx

end OperatorPhaseRetrieval.Three.Model

end

/-! Projection of the scalar output onto an arbitrary last-label block. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace WhiteNoise.Realization
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
    {W : WhiteNoise T} (I : W.Realization A) (D : Submodule ℝ T)

def onBlock := (W.block A D).starProjection.comp I.coeffL

theorem onBlock_value (w : W.LastWord A) (h : w.last ∈ D) :
    I.onBlock D (W.value A w) = wordTensor w := by
  change (W.block A D).starProjection (I.coeff (W.value A w)) = _
  rw [I.coeff_word]
  exact Submodule.starProjection_eq_self_iff.mpr
    (generator (fun v : {z : W.LastWord A // z.last ∈ D} => wordTensor v.val) ⟨w,h⟩).property

theorem onBlock_perp (w : W.LastWord A) (h : w.last ∈ Dᗮ) :
    I.onBlock D (W.value A w) = 0 := by
  change (W.block A D).starProjection (I.coeff (W.value A w)) = 0
  rw [I.coeff_word]
  apply (W.block A D).starProjection_apply_eq_zero_iff.mpr
  let L := innerSL ℂ (wordTensor w)
  have he : W.block A D ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,hz⟩,rfl⟩
    change ⟪wordTensor w,wordTensor z⟫_ℂ = 0
    rw [wordTensor,wordTensor,tens_inner,W.letter_inner,D.inner_left_of_mem_orthogonal hz h,
      Complex.ofReal_zero,zero_mul]
  exact fun _ hx => inner_eq_zero_symm.mp (he hx)

theorem onBlock_active (S : Submodule ℝ T) (h : S ≤ Dᗮ) {x : C2}
    (hx : x ∈ W.activeSpace S) : I.onBlock D x = 0 := by
  have he : W.activeSpace S ≤ LinearMap.ker (I.onBlock D).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (I.onBlock D).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change I.onBlock D (W.letter z.val) = 0
    have hh := I.onBlock_perp D (W.bare A z.val) (h z.property)
    rwa [W.bare_value A _ rfl] at hh
  exact he hx

theorem onBlock_constant (x : C2) : I.onBlock D (constantPart x) = 0 := by
  rw [constantPart_apply,map_smul]
  have h : I.onBlock D vacuum = 0 := by
    change (W.block A D).starProjection (I.coeff vacuum) = 0
    rw [I.coeff_vacuum,map_zero]
  rw [h,smul_zero]

theorem onBlock_bound (x : C2) : ‖I.onBlock D x‖ ≤ ‖x‖ :=
  ((W.block A D).norm_starProjection_apply_le _).trans (I.norm_coeff x)

end WhiteNoise.Realization

namespace Construction
variable (C : Construction) (i : Fin 3) (g : GroupIndex)

def measured := (C.M.I.onBlock (C.M.L.passiveSpace g.1 g.2)).comp
  (C.U i).toContinuousLinearEquiv.toContinuousLinearMap

theorem measured_other {x : C2} (hx : x ∈ C.M.other C.P i) : C.measured i g x = 0 := by
  change C.M.I.onBlock _ (C.U i x) = _
  apply C.M.I.onBlock_active _ C.M.L.activeSpace (fun _ h _ h' =>
    inner_eq_zero_symm.mp (C.M.L.passive_orth g.1 g.2 h' _ h))
  rw [C.seed i x hx.1.1]
  exact C.M.other_visible _ _ _ hx

theorem measured_vacuum : C.measured i g vacuum = 0 := by
  change C.M.I.onBlock _ (C.U i vacuum) = _
  rw [C.vacuum_map]
  have h := C.M.I.onBlock_constant (C.M.L.passiveSpace g.1 g.2) vacuum
  rwa [constantPart_apply,vacuum_inner,one_smul] at h

theorem measured_terminal {x : C2} (hx : x ∈ InputLabels.terminal C.M.D C.M.W i) :
    C.measured i g x = C.measured i g (C.privatePart i x) := by
  have h₀ : constantPart x ∈ InputLabels.terminal C.M.D C.M.W i :=
    (InputLabels.terminal _ _ _).smul_mem _ (InputLabels.seed_le C.M.D C.M.W i (InputLabels.seed_constant _ _))
  have h₁ : x - constantPart x ∈ C.M.source i :=
    ⟨(InputLabels.terminal _ _ _).sub_mem hx h₀,remove_constant _⟩
  have he := C.measured_other i g (residual_mem_inf (C.M.private_le C.P i) h₁)
  have hv := (C.P.part i).starProjection_apply_eq_zero_iff.mpr (vacuum_orth (C.P.rich i).centered)
  simp only [constantPart_apply,map_sub,map_smul,hv,C.measured_vacuum,smul_zero,sub_zero,
    sub_eq_zero] at he
  exact he

end Construction
end OperatorPhaseRetrieval.Three

end

/-! The exact passive coefficient identity. The only omitted term comes
from the private input of the measuring setting. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Construction
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (C : Construction) (i : Fin 3) (g : GroupIndex)

def packed : C.M.data →L[ℂ] HT C2 C2 :=
  (pack (C.M.route g) (C.U i).toContinuousLinearEquiv.toContinuousLinearMap).comp
    C.M.data.subtypeL

theorem packed_entry (w : C.M.Entry) :
    C.packed i g (C.M.basisEntry w) = tens (C.M.label g w.index) (C.U i w.past) := by
  let V := (C.U i).toContinuousLinearEquiv.toContinuousLinearMap
  change pack (C.M.route g) V (tens (C.M.pair w.index) w.past) = _
  rw [pack_tens,C.M.route_pair]
  rfl

theorem last_in (h : i ≠ g.1) (w : C.M.Entry) :
    (C.M.L.place i (g.1,g.2,w.index.1) w.index.2).later ∈ C.M.L.passiveSpace g.1 g.2 := by
  simp only [LabelSystem.place,if_neg h,LabelSystem.passive]
  exact C.M.L.C.mem_group (S := {k | ∃ d : Bool, k = Sum.inr (g.1,g.2,d)})
    ⟨_,rfl⟩ _

theorem last_orth {j : GroupIndex} (h : g ≠ j) (w : C.M.Entry) :
    (C.M.L.place i (j.1,j.2,w.index.1) w.index.2).later ∈
      (C.M.L.passiveSpace g.1 g.2)ᗮ := by
  simp only [LabelSystem.place,LabelSystem.active,LabelSystem.passive,LabelSystem.passiveSpace]
  split
  · exact C.M.L.C.map_orth_group (by simp) _
  · apply C.M.L.C.map_orth_group
    rintro ⟨d,hde⟩
    have hh := Prod.mk.inj (Sum.inr.inj hde)
    exact h (Prod.ext hh.1.symm (Prod.mk.inj hh.2).1.symm)

theorem measured_push (hi : i ≠ g.1) (j : GroupIndex) (w : C.M.Entry) :
    C.measured i g (C.M.push i j w) = C.packed i g (C.M.tr i g (C.M.push i j w)) := by
  let p := C.M.L.place i (j.1,j.2,w.index.1) w.index.2
  have he : C.U i (C.M.push i j w) = p.act C.M.W (C.U i w.past) :=
    C.step i (PairIndex.symbol j w.index) _ w.before
  change C.M.I.onBlock (C.M.L.passiveSpace g.1 g.2) (C.U i (C.M.push i j w)) = _
  refine (congrArg (C.M.I.onBlock (C.M.L.passiveSpace g.1 g.2)) he).trans ?_
  refine Eq.trans ?_ (congrArg (C.packed i g) (C.M.tr_push i g j w)).symm
  by_cases h : g = j
  · subst j
    refine (C.M.I.onBlock_value _ (p.outerWord C.M.W (C.U i w.past)) (C.last_in i g hi w)).trans ?_
    refine Eq.trans ?_ ((congrArg (C.packed i g) (if_pos (rfl : g = g))).trans
      (C.packed_entry i g w)).symm
    have hh := (C.time_iff i w.index.2.start w.past).mpr w.before
    change tens (C.M.W.letter p.later) (p.prev C.M.W (C.U i w.past)) = _
    simp only [p,LabelSystem.place,if_neg hi,Letters.prev,decide_eq_false hi,Bool.false_eq_true,
      if_false]
    rw [show C.M.W.pastPart (clockCuts.cut w.index.2.start) (C.U i w.past) = _ from hh]
    rfl
  · refine (C.M.I.onBlock_perp _ (p.outerWord C.M.W (C.U i w.past)) (C.last_orth i g h w)).trans ?_
    rw [if_neg h,map_zero]

theorem block_formula (hi : i ≠ g.1) (x : C2) :
    C.measured i g x = C.packed i g (C.M.tr i g x) + C.measured i g (C.privatePart i x) := by
  let L := (C.packed i g).comp (C.M.tr i g) + (C.measured i g).comp (C.privatePart i)
  apply C.M.push_ext i (C.measured i g) L _ _ x
  · intro y hy
    change _ = C.packed i g (C.M.tr i g y) + C.measured i g (C.privatePart i y)
    rw [C.M.tr_apply,C.M.Trow_terminal _ _ hy,map_zero,zero_add,C.measured_terminal _ _ hy]
  · intro j w
    have he : C.privatePart i (C.M.push i j w) = 0 :=
      (C.P.part i).starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le
        ((C.P.sub i).trans inf_le_left) (C.M.push_perp_core i j w))
    change _ = C.packed i g (C.M.tr i g (C.M.push i j w)) +
      C.measured i g (C.privatePart i (C.M.push i j w))
    have h₀ := (congrArg (C.measured i g) he).trans (map_zero _)
    refine (C.measured_push i g hi j w).trans ?_
    exact ((congrArg (fun z => C.packed i g (C.M.tr i g (C.M.push i j w)) + z) h₀).trans
      (add_zero _)).symm

theorem block_error (hi : i ≠ g.1) (x : C2) :
    ‖C.packed i g (C.M.tr i g x) - C.measured i g x‖ ≤ ‖C.personal i x‖ := by
  rw [C.block_formula i g hi,← sub_sub,sub_self,zero_sub,norm_neg]
  have hh : ‖C.privatePart i x‖ ≤ ‖C.personal i x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [C.personal_norm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (C.M.I.onBlock_bound _ (C.U i (C.privatePart i x))).trans
    (((C.U i).norm_map _).trans_le hh)

end OperatorPhaseRetrieval.Three.Construction

end

/-! Reconstruction and the elementary upper estimate needed for readout. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace Construction
variable (C : Construction)

theorem private_sum (x : C2) :
    C.M.base.starProjection x = ∑ i, C.privatePart i x := by
  apply sub_eq_zero.mp
  have hh : C.M.base.starProjection x ∈ C.M.base := (C.M.base.orthogonalProjectionOnto _).property
  have hu (i : Fin 3) := C.private_mem i x
  refine C.P.total _ (C.M.base.sub_mem hh (C.M.base.sum_mem fun i _ => C.P.sub i (hu i))) ?_
  intro i y hy
  rw [inner_sub_right,inner_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have h₁ := C.M.base.inner_right_of_mem_orthogonal (C.P.sub i hy)
      (Submodule.sub_starProjection_mem_orthogonal x)
    have h₂ := (C.P.part i).inner_right_of_mem_orthogonal hy
      (Submodule.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right,sub_eq_zero] at h₁ h₂
    exact sub_eq_zero.mpr (h₁.symm.trans h₂)
  · intro j _ hji
    exact C.P.disjoint j i hji (hu j) _ hy

theorem private_norm_le (i : Fin 3) (x : C2) : ‖C.privatePart i x‖ ≤ ‖C.personal i x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [C.personal_norm]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem primary_le (x : C2) : ‖C.M.primary x‖ ≤ ∑ i, ‖C.personal i x‖ := by
  have he := C.M.base_proj x
  rw [C.private_sum,Fin.sum_univ_three,eq_comm,sub_eq_iff_eq_add'] at he
  have hh : C.M.primary x = C.personal 0 x + C.privatePart 1 x + C.privatePart 2 x := by
    change C.M.primary x = constantPart x + C.privatePart 0 x + _ + _
    rw [he]; abel
  rw [hh,Fin.sum_univ_three]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl (C.private_norm_le _ _)))
    (C.private_norm_le _ _))

theorem sum_input (f : InputIndex → ℝ) :
    (∑ j, f j) = ∑ i : Fin 3, ∑ r : Bool, (f ((i,r),false) + f ((i,r),true)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem total_input (x : C2) :
    ‖x‖ ≤ ∑ j : Fin 3, (‖C.personal j x‖ +
      ∑ r : Bool, (‖C.M.u (j,r) x‖ + ‖C.M.v (j,r) x‖)) := by
  rw [Finset.sum_add_distrib]
  have h := norm_add_le (C.M.primary x) (∑ j, C.M.insert j (C.M.take j x))
  rw [C.M.reconstruction] at h
  refine h.trans (add_le_add (C.primary_le _) ((norm_sum_le _ _).trans ?_))
  simp only [C.M.insert_norm]
  exact (sum_input (fun j => ‖C.M.take j x‖)).le

end Construction
end OperatorPhaseRetrieval.Three

end

/-! The three constructed measurements meet all of the readout hypotheses. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace Construction
variable (C : Construction)

theorem own_low (j : Fin 3) (r : Bool) (x : C2) :
    ‖C.M.v (j,r) x‖ ≤ lowSize C.M.W (C.U j x) := by
  have hh := C.side_bound j (j,r) x
  change ‖selectMate j (j,r) (C.M.u _ x) (C.M.v _ x)‖ ≤ _ at hh
  rwa [mate_self (j,r)] at hh

theorem next_low (j : Fin 3) (r : Bool) (x : C2) :
    ‖pairedMate (alpha r) beta (C.M.u (j,r) x) (C.M.v (j,r) x)‖ ≤
      lowSize C.M.W (C.U (j+1) x) := by
  have hh := C.side_bound (j+1) (j,r) x
  change ‖selectMate (j+1) (j,r) (C.M.u _ x) (C.M.v _ x)‖ ≤ _ at hh
  rwa [mate_next (j,r)] at hh

theorem last_low (j : Fin 3) (r : Bool) (x : C2) :
    ‖pairedMate (star (alpha r)) (-beta) (C.M.u (j,r) x) (C.M.v (j,r) x)‖ ≤
      lowSize C.M.W (C.U (j+2) x) := by
  have hh := C.side_bound (j+2) (j,r) x
  change ‖selectMate (j+2) (j,r) (C.M.u _ x) (C.M.v _ x)‖ ≤ _ at hh
  rwa [mate_last (j,r)] at hh

theorem tr_next (j : Fin 3) (r : Bool) (x : C2) :
    C.M.tr (j+1) (j,r) x = pairedRow (alpha r) beta (C.M.u (j,r) x) (C.M.v (j,r) x) := by
  have he : choice (j+1) (j,r) = ⟨alpha r,beta,alpha_beta _⟩ :=
    (cyclic_choice (j,r,false)).2.1
  rw [C.M.tr_apply,Model.Trow,he]

theorem tr_last (j : Fin 3) (r : Bool) (x : C2) :
    C.M.tr (j+2) (j,r) x =
      pairedRow (star (alpha r)) (-beta) (C.M.u (j,r) x) (C.M.v (j,r) x) := by
  have he : choice (j+2) (j,r) = ⟨star (alpha r),-beta,alpha_beta_other _⟩ :=
    (cyclic_choice (j,r,false)).2.2
  rw [C.M.tr_apply,Model.Trow,he]

def coordinates (j : Fin 3) (r k : Bool) :=
  C.M.data.subtype.comp (C.M.take ((j,r),k)).toLinearMap

def readout : Readout Signal C.M.pairSpace C.U where
  W := C.M.W
  p := C.personal
  x j r := C.coordinates j r false
  y j r := C.coordinates j r true
  V j r := C.view (j+1) (j,r)
  V' j r := C.view (j+2) (j,r)
  total := C.total_input
  priv _ _ := C.personal_bound
  own := C.own_low
  mate := C.next_low
  mate' := C.last_low
  frame j r := C.earlier_frame (last_ne_next j).symm (j,r)
  passive j r x := by
    have hh := C.block_error (j+1) (j,r) (next_ne j) x
    rw [C.tr_next] at hh
    exact hh
  passive' j r x := by
    have hh := C.block_error (j+2) (j,r) (last_ne j) x
    rw [C.tr_last] at hh
    exact hh

theorem no_spike : ¬ Spike C.U := C.readout.no_spike

end Construction
end OperatorPhaseRetrieval.Three

end
