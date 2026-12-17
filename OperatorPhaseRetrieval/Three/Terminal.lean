import OperatorPhaseRetrieval.Three.Channels

/-! A real family of centered vectors with the deterministic inner products
and time cuts. Positive and negative circular coordinates are such families. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
variable {W : WhiteNoise T}

structure Mode (W : WhiteNoise T) (A : CutFamily T) where
  vector : T → C2
  gram : ∀ x y, ⟪vector x,vector y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ)
  centered : ∀ x, ⟪WhiteNoise.vacuum,vector x⟫_ℂ = 0
  cut : ∀ t x, W.pastPart (A.cut t) (vector x) = vector (A.part x t)

theorem WhiteNoise.vacuum_letter (W : WhiteNoise T) (x : T) :
    ⟪WhiteNoise.vacuum,W.letter x⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (W.letter_mean x)
  filter_upwards [WhiteNoise.vacuum_ae] with ω h
  simp [h,RCLike.inner_apply]

def WhiteNoise.deterministic (W : WhiteNoise T) (A : CutFamily T) : Mode W A :=
  ⟨W.letter,W.letter_inner,W.vacuum_letter,fun t x => W.cut_letter A x t⟩

namespace Mode

def half : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem half_sq : star half * half = 1/2 := by
  have he : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [half,Complex.star_def,map_inv₀,Complex.conj_ofReal,← pow_two,inv_pow,he,one_div]

def complexPair (x y : C2) := half • (x - Complex.I • y)

theorem complexPair_inner (x y u v : C2) :
    ⟪complexPair x y,complexPair u v⟫_ℂ =
      (⟪x,u⟫_ℂ + ⟪y,v⟫_ℂ + Complex.I * (⟪y,u⟫_ℂ - ⟪x,v⟫_ℂ))/2 := by
  rw [complexPair,complexPair,inner_smul_left,inner_smul_right,← mul_assoc,starRingEnd_apply,
    half_sq]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,starRingEnd_apply]
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [hi]
  linear_combination -⟪y,v⟫_ℂ / 2 * Complex.I_sq

def encode (D : Mode W A) (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T) (h : T) (z : C2) :=
  complexPair (D.vector (p.send (J z) h)) (D.vector (p.send (J (Complex.I • z)) h))

theorem real_isometry_inner (J : C2 →ₗᵢ[ℝ] T) (u v : C2) :
    ⟪J u,J v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  have h := norm_add_sq_real (J u) (J v)
  rw [← J.map_add,J.norm_map,J.norm_map,J.norm_map,norm_add_sq (𝕜 := ℂ),
    RCLike.re_to_complex] at h
  linarith

theorem encode_inner (D : Mode W A) (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T)
    (h k : T) (u v : C2) :
    ⟪D.encode p J h u,D.encode p J k v⟫_ℂ = (⟪h,k⟫_ℝ : ℂ) * ⟪u,v⟫_ℂ := by
  simp only [encode,complexPair_inner,D.gram,p.gram,real_isometry_inner,
    inner_smul_left,inner_smul_right,Complex.conj_I]
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im]

theorem encode_centered (D : Mode W A) (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T)
    (h : T) (z : C2) : ⟪WhiteNoise.vacuum,D.encode p J h z⟫_ℂ = 0 := by
  simp [encode,complexPair,inner_smul_right,inner_sub_right,D.centered]

theorem encode_cut (D : Mode W A) (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T)
    (h : T) (z : C2) (t : ℝ) :
    W.pastPart (A.cut t) (D.encode p J h z) = D.encode p J (A.part h t) z := by
  have he := D.cut t
  unfold WhiteNoise.pastPart at *
  simp only [encode,complexPair,map_smul,map_sub,he,p.commute]

end Mode
end OperatorPhaseRetrieval.Three

end

/-! Any full deterministic mode can carry the centered part of the entire
scalar space by an isometry that preserves every cut. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

theorem Total.eq_maps {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {v : ι → E} (hv : Total ℂ v)
    (P Q : E →L[ℂ] F) (h : ∀ i, P (v i) = Q (v i)) (x : E) : P x = Q x := by
  let L := P-Q
  have hh : ⊤ ≤ LinearMap.ker L.toLinearMap := by
    rw [← show (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ from hv]
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (h i)
  exact sub_eq_zero.mp (hh (show x ∈ (⊤ : Submodule ℂ E) from trivial))

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
variable {W : WhiteNoise T}
local notation "C2" => Lp ℂ 2 normalProduct

open WhiteNoise
abbrev meanZero := LinearMap.ker (innerSL ℂ vacuum).toLinearMap

namespace Mode
variable (D : Mode W A) (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T)

abbrev space := generated D.vector

def coded : Option (W.LastWord A) → C2
  | none => vacuum
  | some w => D.encode p J w.last w.past

theorem coded_gram (x y : Option (W.LastWord A)) :
    ⟪W.allWords A x,W.allWords A y⟫_ℂ = ⟪D.coded p J x,D.coded p J y⟫_ℂ := by
  cases x <;> cases y
  · rfl
  · rw [allWords,allWords,coded,coded,W.word_centered,D.encode_centered]
  · rw [allWords,allWords,coded,coded,← inner_conj_symm,W.word_centered,
      ← inner_conj_symm (𝕜 := ℂ) (D.encode _ _ _ _) vacuum,D.encode_centered]
  · rw [allWords,allWords,coded,coded,W.word_inner,W.letter_inner,D.encode_inner]

theorem encode_mem (h : T) (z : C2) : D.encode p J h z ∈ D.space := by
  exact D.space.smul_mem _ (D.space.sub_mem (generator D.vector _).property
    (D.space.smul_mem _ (generator D.vector _).property))

theorem space_centered : D.space ≤ meanZero := by
  refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ vacuum).isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact D.centered x

include p J in
theorem coding (h : Total ℂ (W.allWords A)) :
    ∃ V : C2 →ₗᵢ[ℂ] C2, V vacuum = vacuum ∧
      (∀ t z, V (W.pastPart (A.cut t) z) = W.pastPart (A.cut t) (V z)) ∧
      ∀ z ∈ meanZero, V z ∈ D.space := by
  obtain ⟨V,hV⟩ := isometry_of_total _ _ h (D.coded_gram p J)
  have he : V vacuum = vacuum := hV none
  have hw (w : W.LastWord A) : V (W.value A w) = D.encode p J w.last w.past := hV (some w)
  refine ⟨V,he,?_,?_⟩
  · intro t z
    let P := (W.past (A.cut t)).starProjection
    apply h.eq_maps (V.toContinuousLinearMap.comp P) (P.comp V.toContinuousLinearMap) _ z
    rintro (_|w)
    · change V (P vacuum) = P (V vacuum)
      unfold P
      rw [he,Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _),he]
    · change V (W.pastPart (A.cut t) (W.value A w)) =
        W.pastPart (A.cut t) (V (W.value A w))
      rw [w.pastPart_value,hw,hw,D.encode_cut]
      rfl
  · intro z hz
    let L := V.toContinuousLinearMap - (innerSL ℂ vacuum).smulRight vacuum
    have hh : ⊤ ≤ D.space.comap L.toLinearMap := by
      rw [← show (Submodule.span ℂ (Set.range (W.allWords A))).topologicalClosure = ⊤ from h]
      refine Submodule.topologicalClosure_minimal _ ?_
        ((show IsClosed (D.space : Set C2) from isClosed_closure).preimage L.continuous)
      apply Submodule.span_le.mpr
      rintro _ ⟨(_|w),rfl⟩
      · change V vacuum - ⟪vacuum,vacuum⟫_ℂ • vacuum ∈ D.space
        rw [he,vacuum_inner,one_smul,sub_self]; exact zero_mem _
      · change V (W.value A w) - ⟪vacuum,W.value A w⟫_ℂ • vacuum ∈ D.space
        rw [W.word_centered,zero_smul,sub_zero,hw]
        exact D.encode_mem _ _ _ _
    have hv : V z - ⟪vacuum,z⟫_ℂ • vacuum ∈ D.space :=
      hh (show z ∈ (⊤ : Submodule ℂ C2) from trivial)
    change ⟪vacuum,z⟫_ℂ = 0 at hz
    rwa [hz,zero_smul,sub_zero] at hv

end Mode
end OperatorPhaseRetrieval.Three

end

/-! Extending Gram identities from generators to complete spaces. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {ι κ E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem Total.eq_inner {u : ι → E} (h : Total ℂ u) {x y : E}
    (he : ∀ i, ⟪u i,x⟫_ℂ = ⟪u i,y⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  intro z
  apply h.eq_maps (innerSL ℂ x) (innerSL ℂ y) _ z
  intro i
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg (starRingEnd ℂ) (he i)).trans (inner_conj_symm _ _))

theorem Total.zero {u : ι → E} (h : Total ℂ u) {x : E}
    (he : ∀ i, ⟪u i,x⟫_ℂ = 0) : x = 0 :=
  h.eq_inner fun i => (he i).trans (inner_zero_right _).symm

theorem Total.orthogonal {u : ι → E} {v : κ → F} (h : Total ℂ u) (k : Total ℂ v)
    (L : E →L[ℂ] G) (R : F →L[ℂ] G)
    (ho : ∀ i j, ⟪L (u i),R (v j)⟫_ℂ = 0) (x : E) (y : F) :
    ⟪L x,R y⟫_ℂ = 0 := by
  rw [inner_eq_zero_symm]
  apply h.eq_maps ((innerSL ℂ (R y)).comp L) 0 _ x
  intro i
  change ⟪R y,L (u i)⟫_ℂ = 0
  rw [inner_eq_zero_symm]
  exact k.eq_maps ((innerSL ℂ (L (u i))).comp R) 0 (ho i) y

end OperatorPhaseRetrieval.Three

end

/-! The terminal subspaces contain the scalar and full deterministic modes.
The terminal maps below use a specified arrangement of these summands. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
variable (D : InputLabels A) (L : LabelSystem A) (W : WhiteNoise T) (i : Fin 3)
local notation "C2" => Lp ℂ 2 normalProduct

theorem Letters.orth_vacuum (p : Letters A) (x : C2) :
    ⟪p.act W x,vacuum⟫_ℂ = 0 := inner_eq_zero_symm.mp (W.word_centered A _)

theorem Letters.orth_letter (p : Letters A) (x : C2) (u : T)
    (h : p.active = true ∨ ⟪p.later,u⟫_ℝ = 0) : ⟪p.act W x,W.letter u⟫_ℂ = 0 := by
  have he : W.value A (W.bare A u) = W.letter u := W.bare_value A _ rfl
  rw [← he,Letters.act,W.word_inner,W.letter_inner]
  change (⟪p.later,u⟫_ℝ : ℂ) * ⟪p.prev W x,vacuum⟫_ℂ = 0
  rcases h with ha|ho
  · rw [Letters.prev,if_pos ha,inner_eq_zero_symm.mp (W.word_centered A _),mul_zero]
  · rw [ho,Complex.ofReal_zero,zero_mul]

namespace InputLabels

theorem seed_constant : vacuum ∈ seed D W := by
  intro s x _
  exact Letters.orth_vacuum W _ _

theorem seed_letter (u : T) : W.letter u ∈ seed D W := by
  intro s x _
  exact Letters.orth_letter W _ _ _ (.inl rfl)

end InputLabels

namespace LabelSystem

def mode (d : Direction) : Mode W A where
  vector x := W.letter (L.active d x)
  gram _ _ := (W.letter_inner _ _).trans
    (congrArg Complex.ofReal ((L.C.map (.inl d)).inner_map_map _ _))
  centered _ := W.vacuum_letter _
  cut _ _ := (W.cut_letter A _ _).trans (congrArg W.letter (L.C.commute _ _ _))

theorem terminal_constant : vacuum ∈ (L.alphabet i).terminal W := by
  intro s x _
  exact Letters.orth_vacuum W _ _

theorem terminal_channel (d : Direction) (u : T) :
    (L.mode W d).vector u ∈ (L.alphabet i).terminal W := by
  intro s x _
  apply Letters.orth_letter
  by_cases h : i = s.1.1
  · exact .inl (by simp [alphabet,place,h])
  · right
    change ⟪(L.place i s.1 s.2).later,L.active d u⟫_ℝ = 0
    simp only [place,if_neg h,active,passive]
    exact L.C.orth _ _ (by simp) _ _

end LabelSystem

end OperatorPhaseRetrieval.Three

end

/-! A common concrete Gaussian input and three recursive surjective isometries.
The recursion leaves the action on the terminal coordinates free. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace ENNReal
local notation "C2" => Lp ℂ 2 normalProduct

structure Model where
  W : WhiteNoise Signal
  b : HilbertBasis ℕ ℝ Signal
  hb : ∀ i, W.G (b i) = coord i
  I : W.Realization clockCuts
  D : InputLabels clockCuts
  L : LabelSystem clockCuts
  J : C2 →ₗᵢ[ℝ] Signal

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem model_exists : Nonempty Model := by
  obtain ⟨b⟩ := TimeField.basis coord_orthonormal
  obtain ⟨W,hW⟩ := whiteNoise_exists b
  obtain ⟨I,hI⟩ := W.representation clockCuts b hW
  obtain ⟨D⟩ := Channels.exists_channels (Cell × Bool)
  obtain ⟨L⟩ := labels_exist
  obtain ⟨J⟩ := embedding_of_sequence (E := C2) b.orthonormal
  exact ⟨⟨W,b,hW,⟨I,hI⟩,D,L,J⟩⟩

namespace Model
variable (M : Model)

abbrev Choice (i : Fin 3) := TerminalChoice M.D M.L M.W i

def Normalized (R : ∀ i, M.Choice i) : Prop :=
  ∀ i, ((R i).back ⟨vacuum,M.L.terminal_constant M.W i⟩).val = vacuum

abbrev part (t : ℝ) (x : C2) := M.W.pastPart (clockCuts.cut t) x

structure Action (R : ∀ i, M.Choice i) (U : Fin 3 → C2 ≃ₗᵢ[ℂ] C2) : Prop where
  root : ∀ i z, U i ((R i).back z).val = z.val
  fixes : ∀ i, U i vacuum = vacuum
  branch : ∀ i (s : SymbolIndex clockCuts) x, M.part s.2.start x = x →
    U i (InputLabels.push M.D M.W i s x) = (M.L.place i s.1 s.2).act M.W (U i x)
  cut : ∀ i t x, U i (M.part t x) = M.part t (U i x)

theorem realize {R : ∀ i, M.Choice i} (h : M.Normalized R) :
    ∃ U, M.Action R U := by
  choose U hu using fun i => (R i).unitary M.b M.hb
  refine ⟨U,fun i => (hu i).1,?_,fun i => (hu i).2.1,fun i => (hu i).2.2⟩
  intro i
  exact (congrArg (U i) (h i)).symm.trans ((hu i).1 _)

end Model

end OperatorPhaseRetrieval.Three

end

/-! Closed subspaces invariant under the time projections. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
    {W : WhiteNoise T} {S R : Submodule ℂ C2}

structure Invariant (W : WhiteNoise T) (A : CutFamily T) (S : Submodule ℂ C2) : Prop where
  closed : IsClosed (S : Set C2)
  stable : ∀ t x, x ∈ S → W.pastPart (A.cut t) x ∈ S

namespace Invariant

theorem complete (h : Invariant W A S) : CompleteSpace S := h.closed.completeSpace_coe

theorem inf (h : Invariant W A S) (k : Invariant W A R) : Invariant W A (S ⊓ R) :=
  ⟨h.closed.inter k.closed,fun t x hx => ⟨h.stable t x hx.1,k.stable t x hx.2⟩⟩

theorem orth (h : Invariant W A S) : Invariant W A Sᗮ := by
  refine ⟨S.isClosed_orthogonal,?_⟩
  intro t x hx y hy
  rw [pastPart,← Submodule.inner_starProjection_left_eq_right]
  exact hx _ (h.stable t y hy)

theorem projection (h : Invariant W A S) [S.HasOrthogonalProjection] (t : ℝ) (x : C2) :
    S.starProjection (W.pastPart (A.cut t) x) = W.pastPart (A.cut t) (S.starProjection x) :=
  projection_commutes S (W.past (A.cut t)).starProjection
    (fun _ _ => ((W.past (A.cut t)).inner_starProjection_left_eq_right _ _).symm)
    (h.stable t) x

def restriction (h : Invariant W A S) (t : ℝ) : S →L[ℂ] S :=
  ((W.past (A.cut t)).starProjection.comp S.subtypeL).codRestrict S
    (fun z => h.stable t z.val z.property)

theorem symm (h : Invariant W A S) (t : ℝ) (x y : S) :
    ⟪x,h.restriction t y⟫_ℂ = ⟪h.restriction t x,y⟫_ℂ :=
  ((W.past (A.cut t)).inner_starProjection_left_eq_right _ _).symm

theorem mode (D : Mode W A) : Invariant W A D.space := by
  refine ⟨isClosed_closure,?_⟩
  intro t
  change D.space ≤ D.space.comap (W.past (A.cut t)).starProjection.toLinearMap
  refine Submodule.topologicalClosure_minimal _ ?_
    ((show IsClosed (D.space : Set C2) from isClosed_closure).preimage
      (W.past (A.cut t)).starProjection.continuous)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change W.pastPart (A.cut t) (D.vector x) ∈ D.space
  rw [D.cut]
  exact (generator D.vector _).property

theorem meanZero_invariant (W : WhiteNoise T) (A : CutFamily T) :
    Invariant W A meanZero := by
  refine ⟨(innerSL ℂ vacuum).isClosed_ker,?_⟩
  intro t z hz
  change ⟪vacuum,W.pastPart (A.cut t) z⟫_ℂ = 0
  rw [W.prefix_inner _ z _ ((W.mem_past _ _).mp (W.vacuum_past _))]
  exact hz

end Invariant

/-- A centered subspace with at least one full real family of time fields. -/
structure Multiplicity (W : WhiteNoise T) (A : CutFamily T) (S : Submodule ℂ C2) : Prop
    extends Invariant W A S where
  centered : S ≤ meanZero
  contains : ∃ D : Mode W A, ∀ x, D.vector x ∈ S

theorem Mode.multiplicity (D : Mode W A) : Multiplicity W A D.space :=
  ⟨Invariant.mode D,D.space_centered,D,fun x => (generator D.vector x).property⟩

end OperatorPhaseRetrieval.Three

end

/-! Circular signs in each active group. The two signs are orthogonal,
and the two real channels can be recovered by addition and subtraction. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
variable {W : WhiteNoise T}

theorem Mode.orthogonal {D F : Mode W A}
    (h : ∀ x y, ⟪D.vector x,F.vector y⟫_ℂ = 0) : D.space ≤ F.spaceᗮ := by
  refine Submodule.topologicalClosure_minimal _ ?_ F.space.isClosed_orthogonal
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  have he : F.space ≤ LinearMap.ker (innerSL ℂ (D.vector x)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ _).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact h _ _
  exact fun _ hy => inner_eq_zero_symm.mp (he hy)

namespace LabelSystem
variable (L : LabelSystem A) (W : WhiteNoise T)
open Mode

def handed (k : Bool) : ℂ := if k then -1 else 1

theorem mode_gram (d e : Direction) (x y : T) :
    ⟪(L.mode W d).vector x,(L.mode W e).vector y⟫_ℂ =
      if d = e then (⟪x,y⟫_ℝ : ℂ) else 0 := by
  by_cases he : d = e
  · subst d
    rw [if_pos rfl,Mode.gram]
  · change ⟪W.letter (L.C.map (.inl d) x),W.letter (L.C.map (.inl e) y)⟫_ℂ = _
    rw [W.letter_inner,L.C.orth _ _ (by simpa),if_neg he,Complex.ofReal_zero]

def circularVector (r k : Bool) (x : T) :=
  complexPair ((L.mode W (r,false)).vector x)
    (handed k • (L.mode W (r,true)).vector x)

theorem circular_gram (r k s l : Bool) (x y : T) :
    ⟪L.circularVector W r k x,L.circularVector W s l y⟫_ℂ =
      if r = s ∧ k = l then (⟪x,y⟫_ℝ : ℂ) else 0 := by
  unfold circularVector
  rw [complexPair_inner,inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
  by_cases h : r = s
  · subst s
    cases k <;> cases l <;> simp [mode_gram,handed]
  · simp [mode_gram,h]

def circular (r k : Bool) : Mode W A where
  vector := L.circularVector W r k
  gram x y := by simpa using L.circular_gram W r k r k x y
  centered x := by
    simp [circularVector,complexPair,inner_smul_right,inner_sub_right,Mode.centered]
  cut t x := by
    have hc (d : Direction) := (L.mode W d).cut t x
    unfold pastPart at *
    simp only [circularVector,complexPair,map_smul,map_sub,hc]

theorem circular_orth {r k s l : Bool} (h : ¬ (r = s ∧ k = l)) :
    (L.circular W r k).space ≤ (L.circular W s l).spaceᗮ :=
  Mode.orthogonal fun x y => (L.circular_gram W r k s l x y).trans (if_neg h)

theorem circular_terminal (i : Fin 3) (r k : Bool) :
    (L.circular W r k).space ≤ (L.alphabet i).terminal W := by
  refine Submodule.topologicalClosure_minimal _ ?_ ((L.alphabet i).closed_terminal W)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  let S := (L.alphabet i).terminal W
  exact S.smul_mem half (S.sub_mem (L.terminal_channel W i _ x)
    (S.smul_mem Complex.I (S.smul_mem (handed k) (L.terminal_channel W i _ x))))

theorem recover_active (r : Bool) (x : T) :
    let a := (L.circular W r true).vector x
    let b := (L.circular W r false).vector x
    a + b = (2 * half) • (L.mode W (r,false)).vector x ∧
    a - b = (2 * half * Complex.I) • (L.mode W (r,true)).vector x := by
  dsimp only [circular,circularVector,complexPair]
  simp only [handed,if_true,Bool.false_eq_true,if_false]
  constructor <;> module

end LabelSystem
end OperatorPhaseRetrieval.Three

end

/-! A time-preserving partial isometry in the ambient scalar space. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
    {W : WhiteNoise T} {S R : Submodule ℂ C2}

theorem Multiplicity.embedding (s : Invariant W A S) (hs : S ≤ meanZero)
    (r : Multiplicity W A R) (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T)
    (ht : Total ℂ (W.allWords A)) :
    ∃ V : S →ₗᵢ[ℂ] R, ∀ t z, r.restriction t (V z) = V (s.restriction t z) := by
  obtain ⟨D,hD⟩ := r.contains
  obtain ⟨U,_,hc,hm⟩ := D.coding p J ht
  have hr : D.space ≤ R :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hD))
      r.closed
  let V : S →ₗᵢ[ℂ] R :=
    { toLinearMap := (U.toLinearMap.comp S.subtype).codRestrict R
        (fun z => hr (hm _ (hs z.property)))
      norm_map' := fun z => U.norm_map z.val }
  exact ⟨V,fun t z => Subtype.ext (hc t z.val).symm⟩

theorem Multiplicity.equivalence (s : Multiplicity W A S) (r : Multiplicity W A R)
    (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T) (ht : Total ℂ (W.allWords A)) :
    ∃ U : S ≃ₗᵢ[ℂ] R, ∀ t z, r.restriction t (U z) = U (s.restriction t z) := by
  have : CompleteSpace S := s.complete
  have : CompleteSpace R := r.complete
  obtain ⟨a,ha⟩ := r.embedding s.toInvariant s.centered p J ht
  obtain ⟨b,hb⟩ := s.embedding r.toInvariant r.centered p J ht
  obtain ⟨U,hU⟩ := Absorption.exists_equiv a b
  exact ⟨U,fun t z =>
    (Absorption.intertwines a b _ _ (s.symm t) (r.symm t) (ha t) (hb t) U hU z).symm⟩

structure Slice (W : WhiteNoise T) (A : CutFamily T) (S R : Submodule ℂ C2) where
  src : Invariant W A S
  tgt : Invariant W A R
  map : C2 →L[ℂ] C2
  mem : ∀ x, map x ∈ R
  gram : ∀ x, x ∈ S → ∀ y, ⟪map x,map y⟫_ℂ = ⟪x,y⟫_ℂ
  kill : ∀ x ∈ Sᗮ, map x = 0
  cut : ∀ t x, W.pastPart (A.cut t) (map x) = map (W.pastPart (A.cut t) x)

namespace Slice

def extend (s : Invariant W A S) (r : Invariant W A R) (V : S →ₗᵢ[ℂ] R)
    (hv : ∀ t z, r.restriction t (V z) = V (s.restriction t z)) : Slice W A S R := by
  have : CompleteSpace S := s.complete
  let L := R.subtypeL.comp (V.toContinuousLinearMap.comp S.orthogonalProjectionOnto)
  refine ⟨s,r,L,fun x => (V (S.orthogonalProjectionOnto x)).property,?_,?_,?_⟩
  · intro x hx y
    change ⟪V (S.orthogonalProjectionOnto x),V (S.orthogonalProjectionOnto y)⟫_ℂ = _
    rw [V.inner_map_map]
    change ⟪S.starProjection x,S.starProjection y⟫_ℂ = _
    rw [Submodule.starProjection_eq_self_iff.mpr hx,
      ← S.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hx]
  · intro x hx
    change (V (S.orthogonalProjectionOnto x)).val = 0
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx,map_zero,Submodule.coe_zero]
  · intro t x
    have hh := hv t (S.orthogonalProjectionOnto x)
    have he : s.restriction t (S.orthogonalProjectionOnto x) =
        S.orthogonalProjectionOnto (W.pastPart (A.cut t) x) :=
      Subtype.ext (s.projection t x).symm
    rw [he] at hh
    exact congrArg Subtype.val hh

variable (U : Slice W A S R)

def Onto : Prop := ∀ y ∈ R, ∃ x ∈ S, U.map x = y

theorem exists_onto (s : Multiplicity W A S) (r : Multiplicity W A R)
    (p : TimePacking A) (J : C2 →ₗᵢ[ℝ] T) (ht : Total ℂ (W.allWords A)) :
    ∃ V : Slice W A S R, V.Onto := by
  obtain ⟨e,he⟩ := s.equivalence r p J ht
  refine ⟨extend s.toInvariant r.toInvariant e.toLinearIsometry he,?_⟩
  intro y hy
  let x := e.symm ⟨y,hy⟩
  refine ⟨x.val,x.property,?_⟩
  have : CompleteSpace S := s.complete
  change (e (S.orthogonalProjectionOnto x.val)).val = y
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact congrArg Subtype.val (e.apply_symm_apply _)

end Slice
end OperatorPhaseRetrieval.Three

end

/-! Splitting a time-invariant subspace along an orthogonal summand
and joining the two time-preserving maps. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} {S R X Y : Submodule ℂ C2}

theorem residual_mem_inf (hs : S ≤ X) [S.HasOrthogonalProjection]
    {x : C2} (hx : x ∈ X) : x - S.starProjection x ∈ X ⊓ Sᗮ :=
  ⟨X.sub_mem hx (hs (S.orthogonalProjectionOnto x).property),
    Submodule.sub_starProjection_mem_orthogonal _⟩

theorem orthogonal_flip (h : S ≤ Rᗮ) : R ≤ Sᗮ :=
  fun _ hy _ hx => inner_eq_zero_symm.mp (h hx _ hy)

namespace Slice
variable (U : Slice W A S R)

theorem ignore [S.HasOrthogonalProjection] (x : C2) : U.map (S.starProjection x) = U.map x := by
  have hh := U.kill _ (Submodule.sub_starProjection_mem_orthogonal x)
  rw [map_sub,sub_eq_zero] at hh
  exact hh.symm

theorem norm_eq (x : C2) (hx : x ∈ S) : ‖U.map x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),U.gram _ hx,norm_eq_sqrt_re_inner (𝕜 := ℂ) x]

theorem norm_le (x : C2) : ‖U.map x‖ ≤ ‖x‖ := by
  have := U.src.complete
  rw [← U.ignore x,U.norm_eq (S.starProjection x) (S.orthogonalProjectionOnto x).property]
  exact S.norm_starProjection_apply_le _

theorem adj_mem (x : C2) : ContinuousLinearMap.adjoint U.map x ∈ S := by
  have := U.src.complete
  refine (show Sᗮᗮ ≤ S by rw [S.orthogonal_orthogonal]) (show ContinuousLinearMap.adjoint U.map x ∈ Sᗮᗮ from ?_)
  intro y hy
  rw [ContinuousLinearMap.adjoint_inner_right,U.kill y hy,inner_zero_left]

theorem adj_map [S.HasOrthogonalProjection] (x : C2) :
    ContinuousLinearMap.adjoint U.map (U.map x) = S.starProjection x := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,← U.ignore x,U.gram (S.starProjection x) (S.orthogonalProjectionOnto _).property]

theorem adj_cut (t : ℝ) (x : C2) :
    W.pastPart (A.cut t) (ContinuousLinearMap.adjoint U.map x) =
    ContinuousLinearMap.adjoint U.map (W.pastPart (A.cut t) x) := by
  apply ext_inner_right ℂ
  intro y
  rw [pastPart,pastPart,Submodule.inner_starProjection_left_eq_right,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    Submodule.inner_starProjection_left_eq_right]
  exact congrArg (fun z => ⟪x,z⟫_ℂ) (U.cut t y).symm

def join (h : S ≤ X) (k : R ≤ Y) (hx : Invariant W A X) (hy : Invariant W A Y)
    (V : Slice W A (X ⊓ Sᗮ) (Y ⊓ Rᗮ)) : Slice W A X Y where
  src := hx
  tgt := hy
  map := U.map + V.map
  mem x := Y.add_mem (k (U.mem _)) (V.mem x).1
  gram x he y := by
    have := U.src.complete
    have ht := residual_mem_inf h he
    have hh : V.map (x-S.starProjection x) = V.map x := by
      have hp : S.starProjection x ∈ (X ⊓ Sᗮ)ᗮ :=
        fun z hz => inner_eq_zero_symm.mp (hz.2 _ (S.orthogonalProjectionOnto x).property)
      rw [map_sub,V.kill _ hp,sub_zero]
    have hv := V.gram _ ht y
    rw [hh,inner_sub_left] at hv
    have hu := U.gram (S.starProjection x) (S.orthogonalProjectionOnto x).property y
    rw [U.ignore] at hu
    change ⟪U.map x + V.map x,U.map y + V.map y⟫_ℂ = _
    rw [inner_add_left,inner_add_right,inner_add_right,hu,hv,
      R.inner_right_of_mem_orthogonal (U.mem x) (V.mem y).2,
      R.inner_left_of_mem_orthogonal (U.mem y) (V.mem x).2]
    ring
  kill x he := by
    change U.map x + V.map x = 0
    rw [U.kill x (Submodule.orthogonal_le h he),
      V.kill x (Submodule.orthogonal_le inf_le_left he),add_zero]
  cut t x := by
    change W.pastPart (A.cut t) (U.map x + V.map x) = U.map _ + V.map _
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (U.cut t x) (V.cut t x))

theorem join_onto (h : S ≤ X) (k : R ≤ Y) (hx : Invariant W A X) (hy : Invariant W A Y)
    (V : Slice W A (X ⊓ Sᗮ) (Y ⊓ Rᗮ)) (hu : U.Onto) (hv : V.Onto) :
    (U.join h k hx hy V).Onto := by
  have := U.tgt.complete
  intro y he
  obtain ⟨x,hx',hu'⟩ := hu (R.starProjection y) (R.orthogonalProjectionOnto y).property
  obtain ⟨z,hz,hv'⟩ := hv _ (residual_mem_inf k he)
  refine ⟨x+z,X.add_mem (h hx') hz.1,?_⟩
  have ha : x ∈ (X ⊓ Sᗮ)ᗮ := fun _ h' => inner_eq_zero_symm.mp (h'.2 x hx')
  change U.map (x+z) + V.map (x+z) = y
  rw [map_add,map_add,U.kill z hz.2,V.kill x ha,add_zero,zero_add,hu',hv',add_sub_cancel]

end Slice
end OperatorPhaseRetrieval.Three

end
