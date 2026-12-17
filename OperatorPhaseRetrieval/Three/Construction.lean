import OperatorPhaseRetrieval.Three.Terminal

/-! Splitting the nonrecursive, nonconstant input into three private blocks.
Two blocks use separate full channels and the third absorbs the remainder. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} {S R : Submodule ℂ C2}

structure Private (W : WhiteNoise T) (A : CutFamily T) (S : Submodule ℂ C2) where
  part : Fin 3 → Submodule ℂ C2
  rich : ∀ i, Multiplicity W A (part i)
  sub : ∀ i, part i ≤ S
  disjoint : ∀ i j, i ≠ j → part i ≤ (part j)ᗮ
  total : ∀ x ∈ S, (∀ i, x ∈ (part i)ᗮ) → x = 0

namespace Private
theorem split (hs : Invariant W A S) (hz : S ≤ meanZero)
    (F : Fin 3 → Mode W A) (hf : ∀ i, (F i).space ≤ S)
    (ho : ∀ i j, i ≠ j → (F i).space ≤ (F j).spaceᗮ) : Nonempty (Private W A S) := by
  let Z := S ⊓ (F 1).spaceᗮ ⊓ (F 2).spaceᗮ
  have hr : Multiplicity W A Z := by
    refine ⟨(hs.inf (Invariant.mode _).orth).inf (Invariant.mode _).orth,
      fun _ h => hz h.1.1,F 0,?_⟩
    intro x
    have h : (F 0).vector x ∈ (F 0).space := (generator (F 0).vector x).property
    exact ⟨⟨hf _ h,ho 0 1 (by decide) h⟩,ho 0 2 (by decide) h⟩
  let P (i : Fin 3) := if i = 0 then Z else (F i).space
  have he (j : Fin 3) (hj : j ≠ 0) : Z ≤ (F j).spaceᗮ := by
    fin_cases j
    · exact (hj rfl).elim
    · exact fun _ h => h.1.2
    · exact fun _ h => h.2
  refine ⟨⟨P,?_,?_,?_,?_⟩⟩
  · intro i
    unfold P
    split
    · exact hr
    · exact Mode.multiplicity _
  · intro i
    unfold P
    split
    · exact fun _ h => h.1.1
    · exact hf _
  · intro i j h
    by_cases hi : i = 0
    · subst i
      simpa only [P,if_pos rfl,if_neg h.symm] using he j h.symm
    by_cases hj : j = 0
    · subst j
      simpa only [P,if_pos rfl,if_neg hi] using orthogonal_flip (he i hi)
    simpa only [P,if_neg hi,if_neg hj] using ho i j h
  · intro x hx hh
    have h : x ∈ Z := ⟨⟨hx,by simpa [P] using hh 1⟩,by simpa [P] using hh 2⟩
    have h' : x ∈ Zᗮ := by simpa [P] using hh 0
    exact inner_self_eq_zero.mp (h' x h)

theorem other (P : Private W A S) (i : Fin 3) (hr : Invariant W A R)
    (hz : R ≤ meanZero) (hs : S ≤ R) : Multiplicity W A (R ⊓ (P.part i)ᗮ) := by
  obtain ⟨D,hD⟩ := (P.rich (i+1)).contains
  have h : i+1 ≠ i := (by decide : ∀ j : Fin 3, j+1 ≠ j) i
  exact ⟨hr.inf (P.rich i).toInvariant.orth,fun _ hu => hz hu.1,D,fun x =>
    ⟨hs (P.sub _ (hD x)),P.disjoint _ _ h (hD x)⟩⟩

end Private

namespace Model
variable (M : Model)

abbrev base := InputLabels.seed M.D M.W ⊓ meanZero
abbrev source (i : Fin 3) := InputLabels.terminal M.D M.W i ⊓ meanZero
abbrev target (i : Fin 3) := (M.L.alphabet i).terminal M.W ⊓ meanZero
abbrev side (i : Fin 3) := M.source i ⊓ M.baseᗮ
abbrev Parts := Private M.W clockCuts M.base

theorem base_inv : Invariant M.W clockCuts M.base :=
  Invariant.inf ⟨(InputLabels.alphabet M.D).closed_terminal M.W,
    fun t x h => (InputLabels.alphabet M.D).terminal_cut M.W t ⟨x,h⟩⟩ (Invariant.meanZero_invariant _ _)

theorem source_inv (i : Fin 3) : Invariant M.W clockCuts (M.source i) :=
  Invariant.inf ⟨InputLabels.closed_terminal _ _ _,InputLabels.cut_terminal _ _ _⟩
    (Invariant.meanZero_invariant _ _)

theorem target_inv (i : Fin 3) : Invariant M.W clockCuts (M.target i) :=
  Invariant.inf ⟨(M.L.alphabet i).closed_terminal M.W,fun t x h => (M.L.alphabet i).terminal_cut M.W t ⟨x,h⟩⟩
    (Invariant.meanZero_invariant _ _)

theorem base_le (i : Fin 3) : M.base ≤ M.source i :=
  inf_le_inf_right _ (InputLabels.seed_le _ _ _)

theorem parts_exist : Nonempty M.Parts := by
  obtain ⟨C⟩ := Channels.exists_channels (Fin 3)
  let F (i : Fin 3) : Mode M.W clockCuts :=
    { vector := fun x => M.W.letter (C.map i x)
      gram := fun x y => (M.W.letter_inner _ _).trans (congrArg Complex.ofReal
        ((C.map i).inner_map_map x y))
      centered := fun _ => M.W.vacuum_letter _
      cut := fun t x => (M.W.cut_letter clockCuts _ _).trans
        (congrArg M.W.letter (C.commute i t x)) }
  apply Private.split M.base_inv inf_le_right F
  · intro i
    refine Submodule.topologicalClosure_minimal _ ?_ M.base_inv.closed
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨InputLabels.seed_letter _ _ _,(F i).centered x⟩
  · intro i j h
    exact Mode.orthogonal fun x y => (M.W.letter_inner _ _).trans
      (by rw [C.orth i j h x y,Complex.ofReal_zero])

end Model
end OperatorPhaseRetrieval.Three

end

/-! Rotating the full complementary row space against a copy in the private
space. Extra private directions are fixed. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Slice
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} {S R X : Submodule ℂ C2}
variable (V : Slice W A S R) (h : R ≤ Sᗮ)

abbrev back := ContinuousLinearMap.adjoint V.map

theorem back_zero {z : C2} (hz : z ∈ Rᗮ) : V.back z = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [back,ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
  exact R.inner_left_of_mem_orthogonal (V.mem _) hz

theorem sandwich (z : C2) : V.map (V.back (V.map z)) = V.map z := by
  have := V.src.complete
  rw [back,V.adj_map,V.ignore]

theorem back_sandwich (z : C2) : V.back (V.map (V.back z)) = V.back z := by
  have := V.src.complete
  rw [back,V.adj_map,Submodule.starProjection_eq_self_iff.mpr (V.adj_mem _)]

def skew (h : R ≤ Sᗮ) : Skew C2 where
  K := V.map - V.back
  skew x y := by
    change ⟪V.map x - V.back x,y⟫_ℂ = -⟪x,V.map y - V.back y⟫_ℂ
    rw [inner_sub_left,inner_sub_right,back,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  cubic x := by
    have hu (z) := V.kill _ (h (V.mem z))
    have hv (z) := V.back_zero (orthogonal_flip h (V.adj_mem z))
    simp only [sub_apply,map_sub,hu,hv,V.sandwich,V.back_sandwich,map_zero]
    abel

include h in
theorem turn_cut (t a d : ℝ) (x : C2) :
    W.pastPart (A.cut t) ((V.skew h).turn a d x) =
    (V.skew h).turn a d (W.pastPart (A.cut t) x) := by
  have hv := V.cut t
  have hu := V.adj_cut t
  unfold pastPart at *
  simp only [Skew.turn_apply,skew,back,sub_apply,map_sub,map_add,map_smul,hv,hu]

include h in
theorem turn_invariant (hs : S ≤ X) (hr : R ≤ X) {x : C2} (hx : x ∈ X) (a d : ℝ) :
    (V.skew h).turn a d x ∈ X := by
  have hk (z : C2) : (V.skew h).K z ∈ X :=
    X.sub_mem (hr (V.mem z)) (hs (V.adj_mem z))
  rw [Skew.turn_apply]
  exact X.add_mem (X.add_mem hx (X.smul_mem _ (hk _))) (X.smul_mem _ (hk _))

include h in
theorem turn_eq [S.HasOrthogonalProjection] (x : C2) (a d : ℝ) :
    (V.skew h).turn a d x = x + (d:ℂ) • (V.map x - V.back x) +
      ((a:ℂ)-1) • (V.map (V.back x) + S.starProjection x) := by
  have hu := V.kill _ (h (V.mem x))
  have hv := V.back_zero (orthogonal_flip h (V.adj_mem x))
  have he : (V.skew h).K ((V.skew h).K x) = -(V.map (V.back x) + S.starProjection x) := by
    change V.map (V.map x - V.back x) - V.back (V.map x - V.back x) = _
    rw [map_sub,map_sub,hu,hv,back,V.adj_map]
    abel
  rw [Skew.turn_apply,he,smul_neg,← neg_smul,neg_sub]
  rfl

end OperatorPhaseRetrieval.Three.Slice

end

/-! Adjoin the scalar vacuum to a unitary between two centered spaces. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

def constantPart := (innerSL ℂ vacuum).smulRight vacuum

theorem constantPart_apply (z : C2) : constantPart z = ⟪vacuum,z⟫_ℂ • vacuum := rfl

theorem constant_cut {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (W : WhiteNoise T) (B : Submodule ℝ T) (x : C2) :
    W.pastPart B (constantPart x) = constantPart (W.pastPart B x) := by
  rw [constantPart_apply,constantPart_apply,W.prefix_inner B x _
    ((W.mem_past _ _).mp (W.vacuum_past _)),pastPart,map_smul,
    Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _)]

theorem remove_constant (z : C2) : z - constantPart z ∈ meanZero := by
  change ⟪vacuum,z-constantPart z⟫_ℂ = 0
  rw [constantPart_apply,inner_sub_right,inner_smul_right,vacuum_inner,mul_one,sub_self]

theorem vacuum_orth {S : Submodule ℂ C2} (h : S ≤ meanZero) : vacuum ∈ Sᗮ := by
  intro x hx
  exact inner_eq_zero_symm.mp (h hx)

namespace Slice
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} {S R : Submodule ℂ C2}
variable (U : Slice W A (S ⊓ meanZero) (R ⊓ meanZero))

def plus : C2 →L[ℂ] C2 := constantPart + U.map

theorem plus_apply (x : C2) : U.plus x = constantPart x + U.map x := rfl

theorem plus_vacuum : U.plus vacuum = vacuum := by
  rw [U.plus_apply,U.kill _ (vacuum_orth inf_le_right),add_zero,
    constantPart_apply,vacuum_inner,one_smul]

theorem plus_mem (hr : vacuum ∈ R) (z : C2) : U.plus z ∈ R :=
  R.add_mem (R.smul_mem _ hr) (U.mem z).1

theorem plus_cut (t : ℝ) (z : C2) :
    W.pastPart (A.cut t) (U.plus z) = U.plus (W.pastPart (A.cut t) z) := by
  rw [plus_apply,plus_apply]
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (constant_cut W _ _) (U.cut _ _))

theorem plus_gram (hs : vacuum ∈ S) (x : C2) (hx : x ∈ S) (y : C2) :
    ⟪U.plus x,U.plus y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have ht : x - constantPart x ∈ S ⊓ meanZero :=
    ⟨S.sub_mem hx (S.smul_mem _ hs),remove_constant _⟩
  have hh : U.map (x-constantPart x) = U.map x := by
    rw [map_sub,constantPart_apply,map_smul,U.kill _ (vacuum_orth inf_le_right),
      smul_zero,sub_zero]
  have hu := U.gram _ ht y
  rw [hh,inner_sub_left] at hu
  have h₁ (z : C2) : ⟪vacuum,U.map z⟫_ℂ = 0 := (U.mem z).2
  rw [plus_apply,plus_apply,inner_add_left,inner_add_right,inner_add_right,hu,
    constantPart_apply,constantPart_apply,inner_smul_left,inner_smul_left,inner_smul_left,
    inner_smul_right,inner_smul_right,h₁,inner_eq_zero_symm.mp (h₁ _),vacuum_inner]
  ring

theorem adjoin (hs : vacuum ∈ S) (hr : vacuum ∈ R) (hu : U.Onto) :
    ∃ V : S ≃ₗᵢ[ℂ] R, ∀ z, (V z).val = U.plus z.val := by
  let L : S →ₗᵢ[ℂ] R :=
    { toLinearMap := (U.plus.toLinearMap.comp S.subtype).codRestrict R
        (fun z => U.plus_mem hr z.val)
      norm_map' := by
        intro z
        change ‖U.plus z.val‖ = ‖z.val‖
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),U.plus_gram hs _ z.property,
          norm_eq_sqrt_re_inner (𝕜 := ℂ) z.val] }
  have ho : Function.Surjective L := by
    intro y
    have hh : y.val - constantPart y.val ∈ R ⊓ meanZero :=
      ⟨R.sub_mem y.property (R.smul_mem _ hr),remove_constant _⟩
    obtain ⟨x,hx,he⟩ := hu _ hh
    refine ⟨⟨constantPart y.val + x,S.add_mem (S.smul_mem _ hs) hx.1⟩,Subtype.ext ?_⟩
    change U.plus (constantPart y.val + x) = y.val
    have hz : ⟪vacuum,x⟫_ℂ = 0 := hx.2
    rw [map_add,constantPart_apply,map_smul,U.plus_vacuum,U.plus_apply,constantPart_apply,
      hz,zero_smul,zero_add,he,constantPart_apply,add_sub_cancel]
  exact ⟨LinearIsometryEquiv.ofSurjective L ho,fun _ => rfl⟩

end Slice
end OperatorPhaseRetrieval.Three

end

/-! Transporting one coordinate through a unitary on an orthogonal summand,
and precomposing a terminal map with the small rotation. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Slice
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} {S R X Y : Submodule ℂ C2}
variable (U : Slice W A S R)

theorem right_inv (hu : U.Onto) {y : C2} (hy : y ∈ R) : U.map (U.back y) = y := by
  obtain ⟨x,_,rfl⟩ := hu y hy
  exact U.sandwich _

def pull (V : Slice W A X Y) (hu : U.Onto) (h : Y ≤ R) : Slice W A X S where
  src := V.src
  tgt := U.src
  map := U.back.comp V.map
  mem _ := U.adj_mem _
  gram x hx y := by
    change ⟪U.back (V.map x),U.back (V.map y)⟫_ℂ = _
    rw [back,ContinuousLinearMap.adjoint_inner_left,U.right_inv hu (h (V.mem y)),V.gram _ hx]
  kill x hx := by simp [V.kill _ hx]
  cut t x := by
    change W.pastPart (A.cut t) (U.back (V.map x)) = U.back (V.map _)
    rw [U.adj_cut,V.cut]

theorem pull_map (V : Slice W A X Y) (hu : U.Onto) (h : Y ≤ R) (x : C2) :
    U.map ((U.pull V hu h).map x) = V.map x := U.right_inv hu (h (V.mem x))

variable (V : Slice W A X Y)

def rotated (h : Y ≤ Xᗮ) (hx : X ≤ S) (hy : Y ≤ S) (a d : ℝ) (he : a^2 + d^2 = 1) :
    Slice W A S R where
  src := U.src
  tgt := U.tgt
  map := U.map.comp ((V.skew h).turn a d)
  mem _ := U.mem _
  gram x hx' y := by
    let B := (V.skew h).turn a d
    change ⟪U.map (B x),U.map (B y)⟫_ℂ = _
    rw [U.gram _ (V.turn_invariant h hx hy hx' a d)]
    exact ((V.skew h).rotation a d he).inner_map_map _ _
  kill x hx' := by
    have hu := V.kill x (Submodule.orthogonal_le hx hx')
    have hv := V.back_zero (Submodule.orthogonal_le hy hx')
    have hk : (V.skew h).K x = 0 := by
      change V.map x - V.back x = 0
      rw [hu,hv,sub_zero]
    change U.map ((V.skew h).turn a d x) = 0
    rw [Skew.turn_apply,hk,map_zero,smul_zero,smul_zero,add_zero,add_zero,U.kill _ hx']
  cut t x := by
    change W.pastPart (A.cut t) (U.map ((V.skew h).turn a d x)) = U.map _
    rw [U.cut,V.turn_cut]
    rfl

theorem rotated_onto (h : Y ≤ Xᗮ) (hx : X ≤ S) (hy : Y ≤ S) (a d : ℝ)
    (he : a^2 + d^2 = 1) (hu : U.Onto) : (U.rotated V h hx hy a d he).Onto := by
  intro y hR
  obtain ⟨x,hs,rfl⟩ := hu y hR
  refine ⟨_,V.turn_invariant h hx hy hs a (-d),?_⟩
  change U.map ((V.skew h).turn a d ((V.skew h).turn a (-d) x)) = U.map x
  have hom := (V.skew h).reverse a (-d) (by rwa [neg_sq] : a^2 + (-d)^2 = 1) x
  rw [neg_neg] at hom
  rw [hom]

end OperatorPhaseRetrieval.Three.Slice

end

/-! The two deterministic positive groups, and the private copy of the
complementary row space. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

def delta : ℝ := 1/100
def mixCos : ℝ := Real.sqrt (1-delta^2)

theorem mixing_unit : mixCos^2 + delta^2 = 1 := by
  rw [mixCos,Real.sq_sqrt (by norm_num [delta])]
  ring

namespace Model
variable (M : Model) (P : M.Parts) (i : Fin 3)

abbrev positive (r : Bool) := (M.L.circular M.W r true).space
abbrev negative (r : Bool) := (M.L.circular M.W r false).space
abbrev other (P : M.Parts) (i : Fin 3) := M.source i ⊓ (P.part i)ᗮ
abbrev complement (i : Fin 3) := M.target i ⊓ (M.positive false)ᗮ

theorem positive_le (r : Bool) : M.positive r ≤ M.target i :=
  le_inf (M.L.circular_terminal _ _ _ _) (Mode.space_centered _)

theorem group_one_le : M.positive true ≤ M.complement i :=
  le_inf (M.positive_le i _) (M.L.circular_orth _ (by simp))

theorem negative_le (r : Bool) : M.negative r ≤ M.complement i :=
  le_inf (le_inf (M.L.circular_terminal _ _ _ _) (Mode.space_centered _))
    (M.L.circular_orth _ (by simp))

theorem complement_rich : Multiplicity M.W clockCuts (M.complement i) := by
  refine ⟨(M.target_inv i).inf (Invariant.mode _).orth,fun _ h => h.1.2,
    M.L.circular M.W true true,fun x => ?_⟩
  exact M.group_one_le i (generator _ x).property

theorem private_le : P.part i ≤ M.source i := (P.sub _).trans (M.base_le i)

theorem side_le : M.side i ≤ M.other P i :=
  inf_le_inf le_rfl (Submodule.orthogonal_le (P.sub i))

theorem private_orth : P.part i ≤ (M.side i)ᗮ :=
  orthogonal_flip (inf_le_right.trans (Submodule.orthogonal_le (P.sub i)))

theorem side_inv : Invariant M.W clockCuts (M.side i) :=
  (M.source_inv i).inf M.base_inv.orth

/-- F maps the private space onto the directions outside the first positive
group. G maps all other deterministic inputs onto that first group.
J selects the copy of the complementary row in the second group. -/
structure Wiring (P : M.Parts) (i : Fin 3) where
  F : Slice M.W clockCuts (P.part i) (M.complement i)
  G : Slice M.W clockCuts (M.other P i) (M.positive false)
  J : Slice M.W clockCuts (M.side i) (M.positive true)
  ontoF : F.Onto
  ontoG : G.Onto

theorem wiring_exists : Nonempty (M.Wiring P i) := by
  have ht := M.W.words_total clockCuts M.b M.hb
  obtain ⟨F,hF⟩ := Slice.exists_onto (P.rich i) (M.complement_rich i) M.L.pack M.J ht
  have hother : Multiplicity M.W clockCuts (M.other P i) :=
    P.other i (M.source_inv i) inf_le_right (M.base_le i)
  obtain ⟨G,hG⟩ := Slice.exists_onto hother (M.L.circular M.W false true).multiplicity
    M.L.pack M.J ht
  have h₀ : M.side i ≤ meanZero := fun _ h => h.1.2
  obtain ⟨V,hV⟩ := (M.L.circular M.W true true).multiplicity.embedding
    (M.side_inv i) h₀ M.L.pack M.J ht
  exact ⟨⟨F,G,Slice.extend _ _ V hV,hF,hG⟩⟩

end Model
end OperatorPhaseRetrieval.Three

end

/-! Completing the terminal maps with the prescribed mixing parameters. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem relative_complement {S R : Submodule ℂ C2} [S.HasOrthogonalProjection] (h : S ≤ R) :
    R ⊓ (R ⊓ Sᗮ)ᗮ = S := by
  apply le_antisymm
  · intro x hx
    have hh := residual_mem_inf h hx.1
    have he := hx.2 _ hh
    have hf : ⟪x-S.starProjection x,S.starProjection x⟫_ℂ = 0 :=
      S.inner_left_of_mem_orthogonal (S.orthogonalProjectionOnto x).property hh.2
    have hg : x-S.starProjection x = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_right,he,hf,sub_zero]
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hg).symm
  · exact le_inf h (orthogonal_flip inf_le_right)

namespace Slice
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} {S R X : Submodule ℂ C2}

def retarget (U : Slice W A S R) (h : R = X) : Slice W A S X where
  src := U.src
  tgt := h ▸ U.tgt
  map := U.map
  mem x := h.le (U.mem x)
  gram := U.gram
  kill := U.kill
  cut := U.cut

theorem onto_retarget {U : Slice W A S R} (ho : U.Onto) (h : R = X) :
    (U.retarget h).Onto := fun y hy => ho y (h.ge hy)

end Slice

namespace Model.Wiring
variable {M : Model} {P : M.Parts} {i : Fin 3} (L : M.Wiring P i)

def swapIn := L.F.pull L.J L.ontoF (M.group_one_le i)

theorem swapIn_eq (x : C2) : L.F.map (L.swapIn.map x) = L.J.map x :=
  L.F.pull_map L.J L.ontoF (M.group_one_le i) x

theorem rest_eq : M.positive false = M.target i ⊓ (M.complement i)ᗮ :=
  (relative_complement (M.positive_le i false)).symm

def basic := L.F.join (M.private_le P i) inf_le_left (M.source_inv i)
  (M.target_inv i) (L.G.retarget rest_eq)

theorem basic_apply (x : C2) : L.basic.map x = L.F.map x + L.G.map x := rfl

theorem basic_onto : L.basic.Onto :=
  L.F.join_onto _ _ _ _ _ L.ontoF (Slice.onto_retarget L.ontoG _)

def mix := (L.swapIn.skew (M.private_orth P i)).turn mixCos delta

def wired := L.basic.rotated L.swapIn (M.private_orth P i) inf_le_left (M.private_le P i)
    mixCos delta mixing_unit

theorem wired_apply (x : C2) : L.wired.map x = L.F.map (L.mix x) + L.G.map (L.mix x) := rfl

theorem wired_onto : L.wired.Onto :=
  L.basic.rotated_onto _ _ _ _ _ _ _ L.basic_onto

theorem make_choice :
    ∃ R : M.Choice i, (R.back ⟨vacuum,M.L.terminal_constant M.W i⟩).val = vacuum ∧
      ∀ z (hz : z ∈ InputLabels.terminal M.D M.W i), (R.back.symm ⟨z,hz⟩).val =
        L.wired.plus z := by
  have hs := InputLabels.seed_le M.D M.W i (InputLabels.seed_constant _ _)
  have hr := M.L.terminal_constant M.W i
  obtain ⟨V,hV⟩ := L.wired.adjoin hs hr L.wired_onto
  have hcut (t : ℝ) (z : (M.L.alphabet i).terminal M.W) :
      M.part t (V.symm z).val = (V.symm ⟨_,(M.L.alphabet i).terminal_cut M.W t z⟩).val := by
    let x := V.symm z
    let y : InputLabels.terminal M.D M.W i :=
      ⟨_,InputLabels.cut_terminal M.D M.W i t x.val x.property⟩
    have he : V y = ⟨_,(M.L.alphabet i).terminal_cut M.W t z⟩ := by
      apply Subtype.ext
      rw [hV]
      change L.wired.plus (M.part t x.val) = M.part t z.val
      unfold Model.part
      rw [← L.wired.plus_cut,← hV]
      unfold x
      rw [V.apply_symm_apply]
    exact congrArg Subtype.val ((V.symm_apply_apply y).symm.trans (congrArg V.symm he))
  refine ⟨⟨V.symm,hcut⟩,?_,fun z hz => hV ⟨z,hz⟩⟩
  have he : V ⟨vacuum,hs⟩ = ⟨vacuum,hr⟩ :=
    Subtype.ext ((hV _).trans L.wired.plus_vacuum)
  exact congrArg Subtype.val ((congrArg V.symm he).symm.trans (V.symm_apply_apply _))

end Model.Wiring
end OperatorPhaseRetrieval.Three

end

/-! The three unitary maps, including the terminal mixing. All equations
on recursive elements refer to the same maps on the earlier arguments. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

structure Construction where
  M : Model
  P : M.Parts
  routes : ∀ i, M.Wiring P i
  U : Fin 3 → C2 ≃ₗᵢ[ℂ] C2
  vacuum_map : ∀ i, U i vacuum = vacuum
  time : ∀ i t x, U i (M.part t x) = M.part t (U i x)
  seed : ∀ i x, x ∈ InputLabels.terminal M.D M.W i →
    U i x = (routes i).wired.plus x
  step : ∀ i (s : SymbolIndex clockCuts) x, M.part s.2.start x = x →
    U i (InputLabels.push M.D M.W i s x) = (M.L.place i s.1 s.2).act M.W (U i x)

theorem construction_exists : Nonempty Construction := by
  obtain ⟨M⟩ := model_exists
  obtain ⟨P⟩ := M.parts_exist
  let L : ∀ i, M.Wiring P i := fun i => Classical.choice (M.wiring_exists P i)
  choose R hR hL using fun i => (L i).make_choice
  obtain ⟨U,hU⟩ := M.realize (R := R) hR
  refine ⟨⟨M,P,L,U,hU.fixes,hU.cut,?_,hU.branch⟩⟩
  intro i x hx
  let v : InputLabels.terminal M.D M.W i := ⟨x,hx⟩
  have he := hU.root i ((R i).back.symm v)
  rw [(R i).back.apply_symm_apply] at he
  exact he.trans (hL i x hx)

namespace Construction
variable (C : Construction)

theorem time_iff (i : Fin 3) (t : ℝ) (x : C2) :
    C.M.part t (C.U i x) = C.U i x ↔ C.M.part t x = x := by
  rw [← C.time]
  exact (C.U i).injective.eq_iff

theorem increment (i : Fin 3) (a b : ℝ) (x : C2) :
    C.M.W.increment clockCuts a b (C.U i x) =
      C.U i (C.M.W.increment clockCuts a b x) := by
  change C.M.part b (C.U i x) - C.M.part a (C.U i x) = C.U i (C.M.part b x - C.M.part a x)
  rw [map_sub,C.time,C.time]

theorem branch_pair (i : Fin 3) (s : SymbolIndex clockCuts) (x : C2)
    (hx : C.M.part s.2.start x = x) (y : C2) :
    ⟪(C.M.L.place i s.1 s.2).act C.M.W (C.U i x),C.U i y⟫_ℂ =
    ⟪InputLabels.push C.M.D C.M.W i s x,y⟫_ℂ := by
  rw [← C.step i s x hx,(C.U i).inner_map_map]

end Construction
end OperatorPhaseRetrieval.Three

end
