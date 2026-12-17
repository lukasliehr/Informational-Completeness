import OperatorPhaseRetrieval.Three.Passive

/-! Synchronized generation on two Hilbert spaces with time restrictions.
An earlier vector enters a recursive branch only when the corresponding
cut fixes it. Each branch has a fixed earlier time on both sides. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace
open Topology Filter

structure Branches (ι κ : Type*) where
  time : κ → ℝ
  seedGram : ι → ι → ℂ
  gram : κ → κ → ℂ
  cutSeed : ℝ → ι → ι
  cutBranch : ℝ → κ → κ
  sameTime : ∀ t j, time (cutBranch t j) = time j

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {B : Branches ι κ}

structure Presentation (B : Branches ι κ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  cut : ℝ → E →L[ℂ] E
  root : ι → E
  node : κ → E → E
  root_inner : ∀ i j, ⟪root i,root j⟫_ℂ = B.seedGram i j
  orthogonal : ∀ i j x, cut (B.time j) x = x → ⟪root i,node j x⟫_ℂ = 0
  node_inner : ∀ i j x y, cut (B.time i) x = x → cut (B.time j) y = y →
    ⟪node i x,node j y⟫_ℂ = B.gram i j * ⟪x,y⟫_ℂ
  root_cut : ∀ t i, cut t (root i) = root (B.cutSeed t i)
  node_cut : ∀ t j x, cut (B.time j) x = x → cut t (node j x) = node (B.cutBranch t j) x

namespace Presentation

/-- This asks for generation from below, not merely a decomposition into
the root space and one layer of recursive copies of the entire space. -/
def Exhausts (P : Presentation B E) : Prop :=
  ∀ M : Submodule ℂ E, IsClosed (M : Set E) → (∀ i, P.root i ∈ M) →
    (∀ j x, x ∈ M → P.cut (B.time j) x = x → P.node j x ∈ M) →
    (∀ t x, x ∈ M → P.cut t x ∈ M) → ∀ x, x ∈ M

variable (P : Presentation B E) (Q : Presentation B F)

inductive Link : E → F → Prop
  | root (i) : Link (P.root i) (Q.root i)
  | node (i) {x y} (h : Link x y)
      (hx : P.cut (B.time i) x = x) (hy : Q.cut (B.time i) y = y) :
      Link (P.node i x) (Q.node i y)
  | zero : Link 0 0
  | add {x y x' y'} (h : Link x y) (h' : Link x' y') : Link (x+x') (y+y')
  | smul (c : ℂ) {x y} (h : Link x y) : Link (c • x) (c • y)
  | lim {x y} (u : ℕ → E) (v : ℕ → F) (h : ∀ n, Link (u n) (v n))
      (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) : Link x y

variable {P Q}

theorem Link.cut {x y} (h : P.Link Q x y) (t : ℝ) :
    P.Link Q (P.cut t x) (Q.cut t y) := by
  induction h with
  | root i =>
    rw [P.root_cut,Q.root_cut]
    exact .root _
  | node i h hx hy _ =>
    rw [P.node_cut _ _ _ hx,Q.node_cut _ _ _ hy]
    exact .node _ h (by rwa [B.sameTime]) (by rwa [B.sameTime])
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ h h' => rw [map_add,map_add]; exact h.add h'
  | smul c _ h => rw [map_smul,map_smul]; exact h.smul c
  | lim u v _ hu hv ih =>
    exact .lim _ _ ih (((P.cut t).continuous.tendsto _).comp hu)
      (((Q.cut t).continuous.tendsto _).comp hv)

theorem Link.root_pair {x y} (h : P.Link Q x y) (i : ι) :
    ⟪P.root i,x⟫_ℂ = ⟪Q.root i,y⟫_ℂ := by
  induction h with
  | root j => rw [P.root_inner,Q.root_inner]
  | node j _ hx hy _ => rw [P.orthogonal _ _ _ hx,Q.orthogonal _ _ _ hy]
  | zero => simp
  | add _ _ h h' => rw [inner_add_right,inner_add_right,h,h']
  | smul c _ h => rw [inner_smul_right,inner_smul_right,h]
  | lim u v _ hu hv ih =>
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner hu) (tendsto_const_nhds.inner hv) (Eventually.of_forall ih)

theorem Link.node_pair {x y} (i : κ)
    (hx : P.cut (B.time i) x = x) (hy : Q.cut (B.time i) y = y)
    (ih : ∀ u v, P.Link Q u v → ⟪x,u⟫_ℂ = ⟪y,v⟫_ℂ)
    {u v} (h : P.Link Q u v) : ⟪P.node i x,u⟫_ℂ = ⟪Q.node i y,v⟫_ℂ := by
  induction h with
  | root j =>
    rw [inner_eq_zero_symm.mp (P.orthogonal j i x hx),
      inner_eq_zero_symm.mp (Q.orthogonal j i y hy)]
  | node j h' hu hv _ => rw [P.node_inner _ _ _ _ hx hu,Q.node_inner _ _ _ _ hy hv,ih _ _ h']
  | zero => simp
  | add _ _ h h' => rw [inner_add_right,inner_add_right,h,h']
  | smul c _ h => rw [inner_smul_right,inner_smul_right,h]
  | lim a b _ hu hv hh =>
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner hu) (tendsto_const_nhds.inner hv) (Eventually.of_forall hh)

theorem Link.gram {x y} (h : P.Link Q x y) (u v) (g : P.Link Q u v) :
    ⟪x,u⟫_ℂ = ⟪y,v⟫_ℂ := by
  induction h generalizing u v with
  | root i => exact g.root_pair i
  | node i _ hx hy ih => exact g.node_pair i hx hy ih
  | zero => simp
  | add _ _ h h' => rw [inner_add_left,inner_add_left,h _ _ g,h' _ _ g]
  | smul c _ h => rw [inner_smul_left,inner_smul_left,h _ _ g]
  | lim a b _ hu hv ih =>
    exact tendsto_nhds_unique_of_eventuallyEq
      (hu.inner tendsto_const_nhds) (hv.inner tendsto_const_nhds) (Eventually.of_forall fun n => ih n _ _ g)

end Presentation
end OperatorPhaseRetrieval.Three

end

/-! Synchronizing two recursively generated Hilbert spaces, with exact
unitary action on every branch and compatibility with all time cuts. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Presentation
open scoped InnerProductSpace
open Topology Filter

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {B : Branches ι κ}
    {P : Presentation B E} {Q : Presentation B F}

theorem Link.reverse {x y} (h : P.Link Q x y) : Q.Link P y x := by
  induction h with
  | root i => exact .root _
  | node i _ hx hy ih => exact .node i ih hy hx
  | zero => exact .zero
  | add _ _ h h' => exact h.add h'
  | smul c _ h => exact h.smul c
  | lim u v _ hu hv ih => exact .lim v u ih hv hu

theorem Link.norm {x y} (h : P.Link Q x y) : ‖x‖ = ‖y‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) y,h.gram _ _ h]

theorem Link.dist {x y x' y'} (h : P.Link Q x y) (g : P.Link Q x' y') :
    dist x x' = dist y y' := by
  rw [dist_eq_norm,dist_eq_norm,sub_eq_add_neg,sub_eq_add_neg]
  have hg := g.smul (-1)
  simp only [neg_one_smul] at hg
  exact (h.add hg).norm

theorem Link.unique {x y y'} (h : P.Link Q x y) (g : P.Link Q x y') : y = y' :=
  dist_eq_zero.mp ((h.dist g).symm.trans (dist_self _))

def domain (P : Presentation B E) (Q : Presentation B F) : Submodule ℂ E where
  carrier := {x | ∃ y, P.Link Q x y}
  zero_mem' := ⟨0,.zero⟩
  add_mem' := by rintro x z ⟨y,h⟩ ⟨w,g⟩; exact ⟨_,h.add g⟩
  smul_mem' := by rintro c x ⟨y,h⟩; exact ⟨_,h.smul c⟩

theorem domain_closed [CompleteSpace F] (P : Presentation B E) (Q : Presentation B F) :
    IsClosed (P.domain Q : Set E) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u x hu hx
  choose v hv using (show ∀ n : ℕ, ∃ y, P.Link Q (u n) y from hu)
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    simp_rw [fun i j => ((hv i).dist (hv j)).symm]
    exact Metric.cauchySeq_iff.mp hx.cauchySeq
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,.lim u v hv hx hy⟩

theorem Exhausts.exists_link [CompleteSpace F] (hp : P.Exhausts) (Q : Presentation B F)
    (x : E) : ∃ y, P.Link Q x y := by
  refine hp (P.domain Q) (P.domain_closed Q) (fun i => ⟨_,.root i⟩) ?_ ?_ x
  · rintro j z ⟨y,h⟩ hz
    have he := h.cut (B.time j)
    rw [hz] at he
    exact ⟨_,h.node j hz (he.unique h)⟩
  · rintro t z ⟨y,h⟩
    exact ⟨_,h.cut t⟩

/-- The two density arguments may be completely different, for instance
input depth on the left and Gaussian word order on the right. -/
theorem synchronize [CompleteSpace E] [CompleteSpace F] (hp : P.Exhausts) (hq : Q.Exhausts) :
    ∃ U : E ≃ₗᵢ[ℂ] F, (∀ i, U (P.root i) = Q.root i) ∧
      (∀ j x, P.cut (B.time j) x = x → U (P.node j x) = Q.node j (U x)) ∧
      (∀ t x, U (P.cut t x) = Q.cut t (U x)) := by
  let L := {w : E × F // P.Link Q w.1 w.2}
  let l (w : L) := w.val.1
  let r (w : L) := w.val.2
  have hl : Total ℂ l := by
    apply top_unique
    intro x _
    obtain ⟨y,h⟩ := hp.exists_link Q x
    exact (Submodule.span ℂ (Set.range l)).le_topologicalClosure
      (Submodule.subset_span ⟨⟨(x,y),h⟩,rfl⟩)
  have hr : Total ℂ r := by
    apply top_unique
    intro y _
    obtain ⟨x,h⟩ := hq.exists_link P y
    exact (Submodule.span ℂ (Set.range r)).le_topologicalClosure
      (Submodule.subset_span ⟨⟨(x,y),h.reverse⟩,rfl⟩)
  obtain ⟨U,hU⟩ := unitary_of_total l r hl hr (fun i j => i.property.gram _ _ j.property)
  have he {x y} (h : P.Link Q x y) : U x = y := hU ⟨(x,y),h⟩
  have hu (x) : P.Link Q x (U x) := by
    obtain ⟨y,h⟩ := hp.exists_link Q x
    rwa [he h]
  refine ⟨U,fun i => he (.root i),?_,fun t x => he ((hu x).cut t)⟩
  intro j x hx
  have hh := (hu x).cut (B.time j)
  rw [hx] at hh
  exact he ((hu x).node j hx (hh.unique (hu x)))

end OperatorPhaseRetrieval.Three.Presentation

end

/-! Splitting a recursive branch into a generated and an orthogonal part. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Presentation
open scoped InnerProductSpace

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B : Branches ι κ} (P : Presentation B E)

/-- One layer together with the terminal summands is total. -/
def Full : Prop :=
  ∀ z, (∀ i, ⟪P.root i,z⟫_ℂ = 0) →
    (∀ i x, P.cut (B.time i) x = x → ⟪P.node i x,z⟫_ℂ = 0) → z = 0

def branches (M : Submodule ℂ E) : Submodule ℂ E :=
  Submodule.span ℂ {z | ∃ i x, x ∈ M ∧ P.cut (B.time i) x = x ∧ P.node i x = z}

theorem mem_branches (M : Submodule ℂ E) (i : κ) (x : E) (hm : x ∈ M)
    (hx : P.cut (B.time i) x = x) : P.node i x ∈ P.branches M :=
  Submodule.subset_span ⟨i,x,hm,hx,rfl⟩

theorem perp_branches (M : Submodule ℂ E) (z : E) :
    z ∈ (P.branches M)ᗮ ↔
      ∀ i x, x ∈ M → P.cut (B.time i) x = x → ⟪P.node i x,z⟫_ℂ = 0 := by
  constructor
  · intro h i x hm hx
    exact h _ (P.mem_branches M i x hm hx)
  · intro h y hy
    refine Submodule.span_induction (p := fun y _ => ⟪y,z⟫_ℂ = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i,x,hm,hx,rfl⟩
      exact h i x hm hx
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left,ha,hb,add_zero]
    · intro c a _ ha; rw [inner_smul_left,ha,mul_zero]

theorem node_sub (h : P.Full) (i : κ) {x y : E}
    (hx : P.cut (B.time i) x = x) (hy : P.cut (B.time i) y = y) :
    P.node i (x-y) = P.node i x - P.node i y := by
  have hd : P.cut (B.time i) (x-y) = x-y := by rw [map_sub,hx,hy]
  apply sub_eq_zero.mp
  apply h
  · intro k
    rw [inner_sub_right,inner_sub_right,P.orthogonal _ _ _ hd,P.orthogonal _ _ _ hx,
      P.orthogonal _ _ _ hy,sub_zero,sub_zero]
  · intro j u hu
    rw [inner_sub_right,inner_sub_right,P.node_inner _ _ _ _ hu hd,
      P.node_inner _ _ _ _ hu hx,P.node_inner _ _ _ _ hu hy,inner_sub_right,mul_sub,sub_self]

theorem contains_perp [CompleteSpace E] (h : P.Full)
    (hp : ∀ t x y, ⟪x,P.cut t y⟫_ℂ = ⟪P.cut t x,y⟫_ℂ)
    (M : Submodule ℂ E) (hc : IsClosed (M : Set E)) (hr : ∀ i, P.root i ∈ M)
    (hn : ∀ i x, x ∈ M → P.cut (B.time i) x = x → P.node i x ∈ M)
    (ht : ∀ t x, x ∈ M → P.cut t x ∈ M) : (P.branches Mᗮ)ᗮ ≤ M := by
  have : CompleteSpace M := hc.completeSpace_coe
  let R := (P.branches Mᗮ)ᗮ
  have hm : Mᗮ ≤ Rᗮ := by
    intro z hz
    have test (x : E) (hx : x ∈ M) (hx' : x ∈ R) : ⟪x,R.starProjection z⟫_ℂ = 0 := by
      have hh := R.inner_right_of_mem_orthogonal hx' (Submodule.sub_starProjection_mem_orthogonal z)
      rw [inner_sub_right,M.inner_right_of_mem_orthogonal hx hz,zero_sub,neg_eq_zero] at hh
      exact hh
    apply R.starProjection_apply_eq_zero_iff.mp
    apply h
    · intro i
      exact test _ (hr i) ((P.perp_branches _ _).mpr fun j x _ hx =>
        inner_eq_zero_symm.mp (P.orthogonal _ _ _ hx))
    · intro i x hx
      let u := M.starProjection x
      have hu : u ∈ M := (M.orthogonalProjectionOnto _).property
      have he : P.cut (B.time i) u = u :=
        (projection_commutes M _ (hp _) (ht _) x).symm.trans (congrArg M.starProjection hx)
      have hd : P.cut (B.time i) (x-u) = x-u := by rw [map_sub,hx,he]
      have h₀ : ⟪P.node i (x-u),R.starProjection z⟫_ℂ = 0 :=
        (P.perp_branches Mᗮ _).mp ((R.orthogonalProjectionOnto z).property) i _
          (Submodule.sub_starProjection_mem_orthogonal x) hd
      have h₁ : P.node i u ∈ R := by
        apply (P.perp_branches _ _).mpr
        intro j y hy hy'
        rw [P.node_inner _ _ _ _ hy' he,M.inner_left_of_mem_orthogonal hu hy,mul_zero]
      rw [P.node_sub h i hx he,inner_sub_left,test _ (hn _ _ hu he) h₁,sub_zero] at h₀
      exact h₀
  intro z hz
  rw [← M.orthogonal_orthogonal]
  exact Submodule.orthogonal_le hm (R.le_orthogonal_orthogonal hz)

end OperatorPhaseRetrieval.Three.Presentation

end

/-! The output induction for branches that prepend either one or two
Gaussian letters. The terminal summands may mix arbitrary word orders. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {ι κ T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {B : Branches ι κ}
local notation "C2" => Lp ℂ 2 normalProduct

variable (W : WhiteNoise T) (A : CutFamily T)

def withPast (M : Submodule ℂ C2) : Submodule ℂ C2 :=
  Submodule.span ℂ {z | ∃ w : W.LastWord A, w.past ∈ M ∧ W.value A w = z}

theorem withPast_perp (M : Submodule ℂ C2) (z : C2) :
    z ∈ (W.withPast A M)ᗮ ↔ ∀ w : W.LastWord A, w.past ∈ M → ⟪W.value A w,z⟫_ℂ = 0 := by
  constructor
  · intro h w hw
    exact h _ (Submodule.subset_span ⟨w,hw,rfl⟩)
  · intro h x hx
    refine Submodule.span_induction (p := fun v _ => ⟪v,z⟫_ℂ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w,hw,rfl⟩
      exact h w hw
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left,ha,hb,add_zero]
    · intro c v _ hv; rw [inner_smul_left,hv,mul_zero]

def TwoLetters (Q : Presentation B C2) : Prop :=
  ∀ j x, Q.cut (B.time j) x = x →
    ∃ w : W.LastWord A, Q.node j x = W.value A w ∧
      (w.past = x ∨ ∃ u : W.LastWord A, w.past = W.value A u ∧ u.past = x)

theorem output_exhausts (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i)
    (Q : Presentation B C2) (ht : ∀ t, Q.cut t = (W.past (A.cut t)).starProjection)
    (hf : Q.Full) (hl : W.TwoLetters A Q) : Q.Exhausts := by
  intro M hc hr hn hcut
  have hp := Q.contains_perp hf (fun t x y => by
    rw [ht]
    exact ((W.past (A.cut t)).inner_starProjection_left_eq_right _ _).symm)
    M hc hr hn hcut
  let R := (W.withPast A Mᗮ)ᗮ
  have hR : IsClosed (R : Set C2) := Submodule.isClosed_orthogonal _
  have hv : vacuum ∈ M ⊓ R := by
    refine ⟨hp ((Q.perp_branches _ _).mpr ?_),(W.withPast_perp A _ _).mpr ?_⟩
    · intro j x _ hx
      obtain ⟨w,hw,_⟩ := hl j x hx
      rw [hw,inner_eq_zero_symm,W.word_centered]
    · intro w _
      rw [inner_eq_zero_symm,W.word_centered]
  have hs (w : W.LastWord A) (hw : w.past ∈ M ⊓ R) : W.value A w ∈ M ⊓ R := by
    have hu (v : W.LastWord A) (hv : v.past ∈ Mᗮ) :
        ⟪W.value A v,W.value A w⟫_ℂ = 0 := by
      rw [W.word_inner,M.inner_left_of_mem_orthogonal hw.1 hv,mul_zero]
    refine ⟨hp ((Q.perp_branches _ _).mpr ?_),(W.withPast_perp A _ _).mpr hu⟩
    intro j x hx he
    obtain ⟨v,hv,h⟩ := hl j x he
    rw [hv]
    rcases h with h | ⟨u,h₁,h₂⟩
    · exact hu v (h.symm ▸ hx)
    · rw [W.word_inner,h₁,(W.withPast_perp A _ _).mp hw.2 u (h₂.symm ▸ hx),mul_zero]
  have he := W.word_induction A b hb (M ⊓ R) (hc.inter hR) hv hs
  exact fun z => (show z ∈ M ⊓ R by rw [he]; trivial).1

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! A recursive symbol carries an earlier time and one or two Gaussian
letters. Only the outer label changes under a terminal time restriction. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {T κ : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

structure Letters (A : CutFamily T) where
  start : ℝ
  middle : ℝ
  ordered : start ≤ middle
  earlier : T
  later : T
  first : earlier ∈ (A.cut start)ᗮ
  before : earlier ∈ A.cut middle
  second : later ∈ (A.cut middle)ᗮ
  active : Bool

namespace Letters
variable (p : Letters A) (W : WhiteNoise T)

def restrict (t : ℝ) : Letters A where
  start := p.start
  middle := p.middle
  ordered := p.ordered
  earlier := p.earlier
  later := A.part p.later t
  first := p.first
  before := p.before
  second := by
    rcases le_total t p.middle with h|h
    · have h₀ := Submodule.orthogonal_le (A.mono h) p.second
      rw [CutFamily.part,(A.cut t).starProjection_apply_eq_zero_iff.mpr h₀]
      exact zero_mem _
    · have hh := A.diff_mem p.later h
      rw [CutFamily.part,CutFamily.part,
        (A.cut p.middle).starProjection_apply_eq_zero_iff.mpr p.second,sub_zero] at hh
      exact hh
  active := p.active

def innerWord (x : C2) : W.LastWord A :=
  ⟨p.start,p.earlier,W.pastPart (A.cut p.start) x,p.first,W.prefix_based _ _⟩

def prev (x : C2) :=
  if p.active then W.value A (p.innerWord W x) else W.pastPart (A.cut p.start) x

theorem prev_past (x : C2) : W.Based (A.cut p.middle) (p.prev W x) := by
  unfold prev
  split
  · exact (W.mem_past _ _).mp (WhiteNoise.value_past _ p.ordered p.before)
  · exact (W.prefix_based _ _).mono (A.mono p.ordered)

def outerWord (x : C2) : W.LastWord A :=
  ⟨p.middle,p.later,p.prev W x,p.second,p.prev_past W x⟩

def act (x : C2) := W.value A (p.outerWord W x)

theorem cut_act (t : ℝ) (x : C2) :
    W.pastPart (A.cut t) (p.act W x) = (p.restrict t).act W x :=
  (p.outerWord W x).pastPart_value _

def gram (q : Letters A) : ℂ :=
  (⟪p.later,q.later⟫_ℝ : ℂ) * (if p.active then (⟪p.earlier,q.earlier⟫_ℝ : ℂ) else 1)

theorem act_inner (q : Letters A) (h : p.active ≠ q.active → ⟪p.later,q.later⟫_ℝ = 0)
    {x y : C2} (hx : W.pastPart (A.cut p.start) x = x)
    (hy : W.pastPart (A.cut q.start) y = y) :
    ⟪p.act W x,q.act W y⟫_ℂ = p.gram q * ⟪x,y⟫_ℂ := by
  rw [act,act,W.word_inner,W.letter_inner,gram]
  change (⟪p.later,q.later⟫_ℝ : ℂ) * ⟪p.prev W x,q.prev W y⟫_ℂ = _
  by_cases hm : p.active = q.active
  · cases hk : p.active
    · simp [prev,← hm,hk,hx,hy]
    · have hh : q.active = true := hm.symm.trans hk
      simp only [prev,hk,hh,if_true]
      rw [W.word_inner,W.letter_inner]
      simp only [innerWord,hx,hy,mul_assoc]
  · rw [h hm]; simp

theorem split_act {x : C2} (hx : W.pastPart (A.cut p.start) x = x) :
    ∃ w : W.LastWord A, p.act W x = W.value A w ∧
      (w.past = x ∨ ∃ u : W.LastWord A, w.past = W.value A u ∧ u.past = x) := by
  refine ⟨p.outerWord W x,rfl,?_⟩
  change p.prev W x = x ∨ ∃ u : W.LastWord A, p.prev W x = W.value A u ∧ u.past = x
  unfold prev
  split
  · exact .inr ⟨_,rfl,hx⟩
  · exact .inl hx

end Letters

structure Alphabet (A : CutFamily T) (κ : Type*) where
  sym : κ → Letters A
  separate : ∀ i j, (sym i).active ≠ (sym j).active → ⟪(sym i).later,(sym j).later⟫_ℝ = 0
  stop : ℝ → κ → κ
  compat : ∀ t i, sym (stop t i) = (sym i).restrict t

end OperatorPhaseRetrieval.Three

end

/-! The terminal subspace is the full orthogonal complement of the recursive
outputs. Its definition does not require the inverse of the intended unitary. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Alphabet
open MeasureTheory
open scoped InnerProductSpace

variable {T κ : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {A : CutFamily T} (D : Alphabet A κ) (W : WhiteNoise T)
local notation "C2" => Lp ℂ 2 normalProduct

abbrev start (i : κ) := (D.sym i).start

def terminal : Submodule ℂ C2 where
  carrier := {z | ∀ i x, W.pastPart (A.cut (D.start i)) x = x →
    ⟪(D.sym i).act W x,z⟫_ℂ = 0}
  zero_mem' := by intro i x _; simp
  add_mem' := by
    intro x y hx hy i u hu
    rw [inner_add_right,hx i u hu,hy i u hu,zero_add]
  smul_mem' := by
    intro c x hx i u hu
    rw [inner_smul_right,hx i u hu,mul_zero]

theorem closed_terminal : IsClosed (D.terminal W : Set C2) := by
  change IsClosed {z : C2 | ∀ i x, W.pastPart (A.cut (D.start i)) x = x →
    ⟪(D.sym i).act W x,z⟫_ℂ = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

instance complete_terminal : CompleteSpace (D.terminal W) :=
  (D.closed_terminal W).completeSpace_coe

theorem start_stop (t : ℝ) (i : κ) : D.start (D.stop t i) = D.start i := by
  rw [start,D.compat]; rfl

theorem terminal_cut (t : ℝ) (z : D.terminal W) :
    W.pastPart (A.cut t) z.val ∈ D.terminal W := by
  intro i x hx
  have he := z.property (D.stop t i) x (by rwa [D.start_stop])
  rw [D.compat,← Letters.cut_act] at he
  exact ((W.past (A.cut t)).inner_starProjection_left_eq_right _ _).symm.trans he

def rules : Branches (D.terminal W) κ where
  time := D.start
  seedGram x y := ⟪x.val,y.val⟫_ℂ
  gram i j := (D.sym i).gram (D.sym j)
  cutSeed t z := ⟨_,D.terminal_cut W t z⟩
  cutBranch := D.stop
  sameTime := D.start_stop

def output : Presentation (D.rules W) C2 where
  cut t := (W.past (A.cut t)).starProjection
  root := Subtype.val
  node i := (D.sym i).act W
  root_inner _ _ := rfl
  orthogonal i j x hx := inner_eq_zero_symm.mp (i.property j x hx)
  node_inner i j _ _ hx hy := (D.sym i).act_inner W _ (D.separate i j) hx hy
  root_cut _ _ := rfl
  node_cut t j x _ := by
    change W.pastPart (A.cut t) ((D.sym j).act W x) = (D.sym (D.stop t j)).act W x
    rw [D.compat,Letters.cut_act]

theorem output_full : (D.output W).Full := by
  intro z hr hn
  have hz : z ∈ D.terminal W := hn
  exact inner_self_eq_zero.mp (hr ⟨z,hz⟩)

theorem exhausts (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i) :
    (D.output W).Exhausts :=
  W.output_exhausts A b hb _ (fun _ => rfl) (D.output_full W)
    (fun j _ hx => (D.sym j).split_act W hx)

theorem unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ℕ ℝ T) (hb : ∀ i, W.G (b i) = coord i)
    (P : Presentation (D.rules W) E) (hp : P.Exhausts) :
    ∃ U : E ≃ₗᵢ[ℂ] C2, (∀ i, U (P.root i) = i.val) ∧
      (∀ j x, P.cut (D.start j) x = x → U (P.node j x) = (D.sym j).act W (U x)) ∧
      (∀ t x, U (P.cut t x) = W.pastPart (A.cut t) (U x)) :=
  Presentation.synchronize hp (D.exhausts W b hb)

end OperatorPhaseRetrieval.Three.Alphabet

end
