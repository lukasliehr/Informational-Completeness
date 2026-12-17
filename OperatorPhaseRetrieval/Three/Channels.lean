import OperatorPhaseRetrieval.Three.Synchronize
import OperatorPhaseRetrieval.Three.Time

/-! Disjoint time-preserving real label channels for both groups.
Each channel contains a full copy of the original time space. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}

structure Channels (A : CutFamily T) (ι : Type*) where
  map : ι → T →ₗᵢ[ℝ] T
  commute : ∀ i t x, A.part (map i x) t = map i (A.part x t)
  orth : ∀ i j, i ≠ j → ∀ x y, ⟪map i x,map j y⟫_ℝ = 0

namespace Channels

def ofFamily (p : TimePacking A) (v : ι → T) (hv : Orthonormal ℝ v) : Channels A ι where
  map i := { toLinearMap := (p.send (v i)).toLinearMap
             norm_map' := by
               intro x
               change ‖p.send (v i) x‖ = _
               rw [p.norm_send,hv.1,mul_one] }
  commute i t x := p.commute t x (v i)
  orth i j hij x y := (p.gram x y _ _).trans (by rw [hv.2 hij,mul_zero])

theorem exists_channels (ι : Type*) [Countable ι] : Nonempty (Channels clockCuts ι) := by
  obtain ⟨p⟩ := TimePacking.exists_packing
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨b⟩ := TimeField.basis coord_orthonormal
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  exact ⟨ofFamily p _ (b.orthonormal.comp f hf)⟩

variable (C : Channels A ι)

theorem future (i : ι) {x : T} {t : ℝ} (h : x ∈ (A.cut t)ᗮ) :
    C.map i x ∈ (A.cut t)ᗮ := by
  apply (A.cut t).starProjection_apply_eq_zero_iff.mp
  rw [show (A.cut t).starProjection (C.map i x) = _ from C.commute i t x,CutFamily.part,
    (A.cut t).starProjection_apply_eq_zero_iff.mpr h,map_zero]

theorem past (i : ι) {x : T} {t : ℝ} (h : x ∈ A.cut t) : C.map i x ∈ A.cut t := by
  apply Submodule.starProjection_eq_self_iff.mp
  exact (C.commute i t x).trans (congrArg (C.map i) (Submodule.starProjection_eq_self_iff.mpr h))

def group (S : Set ι) := (Submodule.span ℝ {y | ∃ i ∈ S, ∃ x, C.map i x = y}).topologicalClosure

theorem mem_group {S : Set ι} {i : ι} (h : i ∈ S) (x : T) : C.map i x ∈ C.group S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,h,x,rfl⟩)

theorem group_cut (S : Set ι) (t : ℝ) (x : T) (hx : x ∈ C.group S) : A.part x t ∈ C.group S := by
  have he : C.group S ≤ (C.group S).comap (A.cut t).starProjection.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      ((show IsClosed (C.group S : Set T) from isClosed_closure).preimage
        (A.cut t).starProjection.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,x,rfl⟩
    change A.part (C.map i x) t ∈ C.group S
    rw [C.commute]
    exact C.mem_group hi _
  exact he hx

theorem map_orth_group {S : Set ι} {i : ι} (hi : i ∉ S) (x : T) : C.map i x ∈ (C.group S)ᗮ := by
  let L := innerSL ℝ (C.map i x)
  have he : C.group S ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,y,rfl⟩
    exact C.orth i j (fun h => hi (h.symm ▸ hj)) x y
  exact fun _ hy => inner_eq_zero_symm.mp (he hy)

theorem group_orth {S R : Set ι} (h : Disjoint S R) : C.group S ≤ (C.group R)ᗮ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,x,rfl⟩
  exact C.map_orth_group (Set.disjoint_left.mp h hi) x

end Channels

abbrev Direction := Bool × Bool
abbrev Cell := Fin 3 × Direction
abbrev Channel := Direction ⊕ Cell

structure LabelSystem (A : CutFamily T) where
  C : Channels A Channel
  pack : TimePacking A

theorem labels_exist : Nonempty (LabelSystem clockCuts) := by
  obtain ⟨C⟩ := Channels.exists_channels Channel
  obtain ⟨p⟩ := TimePacking.exists_packing
  exact ⟨⟨C,p⟩⟩

end OperatorPhaseRetrieval.Three

end

/-! The cyclic placement of a common label pair. Its two deterministic
inner products multiply, independently of the chosen setting. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}

structure PairLabel (A : CutFamily T) where
  start : ℝ
  middle : ℝ
  ordered : start ≤ middle
  earlier : T
  later : T
  first : earlier ∈ (A.cut start)ᗮ
  before : earlier ∈ A.cut middle
  second : later ∈ (A.cut middle)ᗮ

namespace PairLabel

def stop (z : PairLabel A) (t : ℝ) : PairLabel A :=
  {z with later := A.part z.later t
          second := (Letters.restrict
            ⟨z.start,z.middle,z.ordered,z.earlier,z.later,z.first,z.before,z.second,true⟩ t).second}

def gram (z w : PairLabel A) := (⟪z.later,w.later⟫_ℝ : ℂ) * (⟪z.earlier,w.earlier⟫_ℝ : ℂ)

end PairLabel
abbrev SymbolIndex (A : CutFamily T) := Cell × PairLabel A

namespace LabelSystem
variable (L : LabelSystem A)

def active (d : Direction) (h : T) := L.C.map (.inl d) h
def passive (j : Cell) (h u : T) := L.C.map (.inr j) (L.pack.send u h)

def activeSpace := L.C.group (Set.range Sum.inl)
def passiveSpace (j : Fin 3) (r : Bool) :=
  L.C.group {i | ∃ d : Bool, i = Sum.inr (j,r,d)}

theorem passive_orth (j : Fin 3) (r : Bool) : L.passiveSpace j r ≤ L.activeSpaceᗮ := by
  apply L.C.group_orth
  apply Set.disjoint_left.mpr
  rintro _ ⟨d,rfl⟩ ⟨e,h⟩
  cases h

def place (i : Fin 3) (j : Cell) (z : PairLabel A) : Letters A where
  start := z.start
  middle := z.middle
  ordered := z.ordered
  earlier := z.earlier
  later := if i = j.1 then L.active j.2 z.later else L.passive j z.later z.earlier
  first := z.first
  before := z.before
  second := by
    split
    · exact L.C.future _ z.second
    · exact L.C.future _ (L.pack.future z.second _)
  active := decide (i = j.1)

theorem stop_place (t : ℝ) (i : Fin 3) (j : Cell) (z : PairLabel A) :
    L.place i j (z.stop t) = (L.place i j z).restrict t := by
  unfold place
  by_cases h : i = j.1
  · simp [h,active,Letters.restrict,PairLabel.stop,L.C.commute]
  · simp [h,passive,Letters.restrict,PairLabel.stop,L.C.commute,L.pack.commute]

theorem place_orth (i : Fin 3) {j k : Cell} (hj : j ≠ k) (z w : PairLabel A) :
    ⟪(L.place i j z).later,(L.place i k w).later⟫_ℝ = 0 := by
  simp only [place,active,passive]
  split <;> split
  · apply L.C.orth
    intro he
    exact hj (Prod.ext (by grind) (Sum.inl.inj he))
  · exact L.C.orth _ _ (by simp) _ _
  · exact L.C.orth _ _ (by simp) _ _
  · exact L.C.orth _ _ (fun h => hj (Sum.inr.inj h)) _ _

theorem place_gram (i : Fin 3) (j k : Cell) (z w : PairLabel A) :
    (L.place i j z).gram (L.place i k w) = if j = k then z.gram w else 0 := by
  by_cases hj : j = k
  · subst k
    by_cases h : i = j.1
    · simp [Letters.gram,place,h,active,PairLabel.gram,LinearIsometry.inner_map_map]
    · simp [Letters.gram,place,h,passive,PairLabel.gram,LinearIsometry.inner_map_map,
        L.pack.gram]
  · rw [Letters.gram,L.place_orth i hj,Complex.ofReal_zero,zero_mul,if_neg hj]

def alphabet (i : Fin 3) : Alphabet A (SymbolIndex A) where
  sym z := L.place i z.1 z.2
  separate z w h := L.place_orth i (fun he => h (by simp [place,he])) z.2 w.2
  stop t z := (z.1,z.2.stop t)
  compat t z := L.stop_place t i z.1 z.2

end LabelSystem
end OperatorPhaseRetrieval.Three

end

/-! A common input on the very same scalar Gaussian Hilbert space.
The two copies of each cell are generated by disjoint outer letters. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

abbrev InputLabels (A : CutFamily T) := Channels A (Cell × Bool)

namespace InputLabels
variable (D : InputLabels A) (W : WhiteNoise T)

def letter (j : Cell) (k : Bool) (z : PairLabel A) : Letters A :=
  ⟨z.start,z.middle,z.ordered,z.earlier,D.map (j,k) z.later,
    z.first,z.before,D.future _ z.second,true⟩

def alphabet : Alphabet A (SymbolIndex A × Bool) where
  sym s := letter D s.1.1 s.2 s.1.2
  separate _ _ h := (h rfl).elim
  stop t s := ((s.1.1,s.1.2.stop t),s.2)
  compat t s := by simp [letter,PairLabel.stop,Letters.restrict,D.commute]

abbrev seed := (alphabet D).terminal W

def input (s : SymbolIndex A) (k : Bool) (f : C2) :=
  (letter D s.1 k s.2).act W f

theorem input_cut (s : SymbolIndex A) (k : Bool) (f : C2) (t : ℝ) :
    W.pastPart (A.cut t) (input D W s k f) = input D W (s.1,s.2.stop t) k f := by
  have he := (alphabet D).compat t (s,k)
  exact ((letter D s.1 k s.2).cut_act W t f).trans
    (congrArg (fun z : Letters A => z.act W f) he.symm)

theorem input_inner (s t : SymbolIndex A) (k l : Bool) (f g : C2)
    (hf : W.pastPart (A.cut s.2.start) f = f) (hg : W.pastPart (A.cut t.2.start) g = g) :
    ⟪input D W s k f,input D W t l g⟫_ℂ =
      if s.1 = t.1 ∧ k = l then s.2.gram t.2 * ⟪f,g⟫_ℂ else 0 := by
  unfold input
  refine ((letter D s.1 k s.2).act_inner W (letter D t.1 l t.2)
    (fun h => (h rfl).elim) (x := f) (y := g) hf hg).trans ?_
  by_cases h : s.1 = t.1 ∧ k = l
  · rw [if_pos h]
    simp only [Letters.gram,letter,h.1,h.2,LinearIsometry.inner_map_map,
      if_true,PairLabel.gram]
  · have hn : (s.1,k) ≠ (t.1,l) := fun he => h (Prod.mk.inj he)
    rw [if_neg h]
    simp [Letters.gram,letter,D.orth _ _ hn]

theorem input_seed (s : SymbolIndex A) (k : Bool) (f : C2)
    (hf : W.pastPart (A.cut s.2.start) f = f) {x : C2} (hx : x ∈ seed D W) :
    ⟪input D W s k f,x⟫_ℂ = 0 := hx (s,k) f hf

end InputLabels

structure RowChoice where
  a : ℂ
  b : ℂ
  unit : star a * a + star b * b = 1

def rowChoice (i : Fin 3) (j : Cell) : RowChoice :=
  if i = j.1 then ⟨1,0,by simp⟩ else
    if i = j.1 + 1 then ⟨alpha j.2.1,beta,alpha_beta _⟩ else
      ⟨star (alpha j.2.1),-beta,alpha_beta_other _⟩

namespace RowChoice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : RowChoice)

def first (x y : E) := star r.a • x + star r.b • y
def other (x y : E) := -r.b • x + r.a • y

theorem recover (x y : E) :
    r.a • r.first x y - star r.b • r.other x y = x ∧
    r.b • r.first x y + star r.a • r.other x y = y := by
  have hu : star (star r.a) * star r.a + star (star r.b) * star r.b = 1 := by
    simpa only [star_star,mul_comm] using r.unit
  simpa only [first,other,pairedRow,pairedMate,star_star] using
    row_inverse _ _ hu x y

theorem first_gram {x y u v : E} (h : ⟪x,u⟫_ℂ = ⟪y,v⟫_ℂ)
    (hx : ⟪x,v⟫_ℂ = 0) (hy : ⟪y,u⟫_ℂ = 0) :
    ⟪r.first x y,r.first u v⟫_ℂ = ⟪x,u⟫_ℂ := by
  simp only [first,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_star,← h,hx,hy]
  linear_combination ⟪x,u⟫_ℂ * r.unit

theorem first_other {x y u v : E} (h : ⟪x,u⟫_ℂ = ⟪y,v⟫_ℂ)
    (hx : ⟪x,v⟫_ℂ = 0) (hy : ⟪y,u⟫_ℂ = 0) :
    ⟪r.first x y,r.other u v⟫_ℂ = 0 := by
  simp only [first,other,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_star,← h,hx,hy]
  ring

end RowChoice
end OperatorPhaseRetrieval.Three

end

/-! Rotating the two disjoint input channels isolates one recursive
coordinate at each setting. The other lies in the terminal space. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.InputLabels
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
variable (D : InputLabels A) (W : WhiteNoise T) (i : Fin 3)
local notation "C2" => Lp ℂ 2 normalProduct

def push (s : SymbolIndex A) (x : C2) :=
  (rowChoice i s.1).first (input D W s false x) (input D W s true x)

def side (s : SymbolIndex A) (x : C2) :=
  (rowChoice i s.1).other (input D W s false x) (input D W s true x)

def terminal : Submodule ℂ C2 where
  carrier := {z | ∀ s : SymbolIndex A, ∀ x, W.pastPart (A.cut s.2.start) x = x →
    ⟪push D W i s x,z⟫_ℂ = 0}
  zero_mem' := by intro s x _; simp
  add_mem' := by
    intro x y hx hy s u hu
    rw [inner_add_right,hx s u hu,hy s u hu,zero_add]
  smul_mem' := by
    intro c x hx s u hu
    rw [inner_smul_right,hx s u hu,mul_zero]

theorem closed_terminal : IsClosed (terminal D W i : Set C2) := by
  change IsClosed {z : C2 | ∀ s : SymbolIndex A, ∀ x, W.pastPart (A.cut s.2.start) x = x →
    ⟪push D W i s x,z⟫_ℂ = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

instance complete_terminal : CompleteSpace (terminal D W i) :=
  (closed_terminal D W i).completeSpace_coe

theorem push_cut (s : SymbolIndex A) (x : C2) (t : ℝ) :
    W.pastPart (A.cut t) (push D W i s x) = push D W i (s.1,s.2.stop t) x := by
  have he (k : Bool) := input_cut D W s k x t
  unfold WhiteNoise.pastPart at *
  simp only [push,RowChoice.first,map_add,map_smul,he]

theorem cut_terminal (t : ℝ) (x : C2) (hx : x ∈ terminal D W i) :
    W.pastPart (A.cut t) x ∈ terminal D W i := by
  intro s y hy
  rw [WhiteNoise.pastPart,← Submodule.inner_starProjection_left_eq_right]
  exact (congrArg (fun z => ⟪z,x⟫_ℂ) (push_cut D W i s y t)).trans
    (hx (s.1,s.2.stop t) y hy)

theorem seed_le : seed D W ≤ terminal D W i := by
  intro x hx s y hy
  simp only [push,RowChoice.first,inner_add_left,inner_smul_left,
    input_seed D W s _ y hy hx,mul_zero,add_zero]

theorem push_gram (s t : SymbolIndex A) (x y : C2)
    (hx : W.pastPart (A.cut s.2.start) x = x) (hy : W.pastPart (A.cut t.2.start) y = y) :
    ⟪push D W i s x,push D W i t y⟫_ℂ =
      (if s.1 = t.1 then s.2.gram t.2 else 0) * ⟪x,y⟫_ℂ := by
  unfold push
  have he (k l) := input_inner D W s t k l x y hx hy
  by_cases h : s.1 = t.1
  · rw [h,RowChoice.first_gram]
    all_goals simp [he,h]
  · simp [RowChoice.first,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,he,h]

theorem side_mem (t : SymbolIndex A) (y : C2) (hy : W.pastPart (A.cut t.2.start) y = y) :
    side D W i t y ∈ terminal D W i := by
  intro s x hx
  unfold push side
  have he (k l) := input_inner D W s t k l x y hx hy
  by_cases h : s.1 = t.1
  · rw [h,RowChoice.first_other]
    all_goals simp [he,h]
  · simp [RowChoice.first,RowChoice.other,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,he,h]

theorem exhausts (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i)
    (M : Submodule ℂ C2) (hc : IsClosed (M : Set C2)) (h : terminal D W i ≤ M)
    (hn : ∀ s : SymbolIndex A, ∀ x, x ∈ M → W.pastPart (A.cut s.2.start) x = x → push D W i s x ∈ M)
    (ht : ∀ t x, x ∈ M → W.pastPart (A.cut t) x ∈ M) : ∀ x, x ∈ M := by
  apply (alphabet D).exhausts W b hb M hc (fun z => h (seed_le D W i z.property)) _ ht
  rintro ⟨s,k⟩ x hm hx
  change input D W s k x ∈ M
  have ha := hn s x hm hx
  have hs := h (side_mem D W i s x hx)
  let r := rowChoice i s.1
  have he := r.recover (input D W s false x) (input D W s true x)
  cases k
  · rw [← he.1]
    exact M.sub_mem (M.smul_mem _ ha) (M.smul_mem _ hs)
  · rw [← he.2]
    exact M.add_mem (M.smul_mem _ ha) (M.smul_mem _ hs)

end OperatorPhaseRetrieval.Three.InputLabels

end

/-! Reduction of the three recursive unitaries to time-preserving unitaries
on their nonrecursive parts. Input and output are the same scalar space. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
variable (D : InputLabels A) (L : LabelSystem A) (W : WhiteNoise T) (i : Fin 3)
local notation "C2" => Lp ℂ 2 normalProduct

/-- Written in the inverse direction to index the seed generators by their output. -/
structure TerminalChoice where
  back : (L.alphabet i).terminal W ≃ₗᵢ[ℂ] InputLabels.terminal D W i
  cut : ∀ t z, W.pastPart (A.cut t) (back z).val =
    (back ⟨_,(L.alphabet i).terminal_cut W t z⟩).val

namespace TerminalChoice
variable {D L W i} (R : TerminalChoice D L W i)

def source : Presentation ((L.alphabet i).rules W) C2 where
  cut t := (W.past (A.cut t)).starProjection
  root z := (R.back z).val
  node := InputLabels.push D W i
  root_inner x y := R.back.inner_map_map x y
  orthogonal x j z hz := inner_eq_zero_symm.mp ((R.back x).property j z hz)
  node_inner s t x y hx hy := by
    refine (InputLabels.push_gram D W i s t x y hx hy).trans ?_
    exact congrArg (fun c : ℂ => c * ⟪x,y⟫_ℂ)
      (L.place_gram i s.1 t.1 s.2 t.2).symm
  root_cut := R.cut
  node_cut _ _ _ _ := InputLabels.push_cut D W i _ _ _

theorem exhausts (b : HilbertBasis ℕ ℝ T) (hb : ∀ j, W.G (b j) = coord j) :
    R.source.Exhausts := by
  intro M hc hr hn ht
  apply InputLabels.exhausts D W i b hb M hc _ hn ht
  intro z hz
  let y : InputLabels.terminal D W i := ⟨z,hz⟩
  have he : (R.back (R.back.symm y)).val ∈ M := hr _
  rwa [R.back.apply_symm_apply] at he

theorem unitary (b : HilbertBasis ℕ ℝ T) (hb : ∀ j, W.G (b j) = coord j) :
    ∃ U : C2 ≃ₗᵢ[ℂ] C2,
      (∀ z, U (R.back z).val = z.val) ∧
      (∀ s : SymbolIndex A, ∀ x, W.pastPart (A.cut s.2.start) x = x →
        U (InputLabels.push D W i s x) = (L.place i s.1 s.2).act W (U x)) ∧
      (∀ t x, U (W.pastPart (A.cut t) x) = W.pastPart (A.cut t) (U x)) :=
  (L.alphabet i).unitary W b hb R.source (R.exhausts b hb)

end TerminalChoice
end OperatorPhaseRetrieval.Three

end
