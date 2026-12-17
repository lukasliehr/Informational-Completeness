import Mathlib.Analysis.PSeries
import OperatorPhaseRetrieval.Three.Readout

/-! Divergence of the harmonic weights. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open Filter Finset

def weight (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
def mass (n : ℕ) : ℝ := ∑ i ∈ range n, weight i

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem mass_tendsto : Tendsto mass atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (weight_pos i).le)).mp
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)) 1).mp
  unfold weight at h
  simpa using h

end OperatorPhaseRetrieval.Three

end

/-! A single choice of limiting shell indices. Every member has unbounded
harmonic mass, so finite weighted inequalities give iterated limits. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Filter Finset Topology

theorem harm_unbounded (b : ℝ) : ∃ s, b < harm s := by
  obtain ⟨n,hn⟩ := (mass_tendsto.eventually (eventually_gt_atTop b)).exists
  refine ⟨(range n).image Nat.succ,?_⟩
  rw [harm,sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  simpa [mass,weight] using hn

def harmFilter : Filter ℕ where
  sets := {s | ∃ b : ℝ, ∀ t : Finset ℕ, (∀ i ∈ t, i ∉ s) → harm t ≤ b}
  univ_sets := by
    refine ⟨0,fun t ht => ?_⟩
    have he : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ht i hi trivial
    simp [he,harm]
  sets_of_superset := by
    rintro s t ⟨b,hb⟩ h
    exact ⟨b,fun u hu => hb u fun i hi hi' => hu i hi (h hi')⟩
  inter_sets := by
    classical
    rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,fun u hu => ?_⟩
    have h₁ := ha (u.filter (· ∉ s)) (fun i hi => (mem_filter.mp hi).2)
    have h₂ := hb (u.filter (fun i => ¬i ∉ s)) (fun i hi hit =>
      hu i (mem_filter.mp hi).1 ⟨not_not.mp (mem_filter.mp hi).2,hit⟩)
    have he := add_le_add h₁ h₂
    unfold harm at he
    rw [sum_filter_add_sum_filter_not] at he
    exact he

instance harmFilter_ne : NeBot harmFilter := by
  apply Filter.neBot_iff.mpr
  intro h
  have he : (∅ : Set ℕ) ∈ harmFilter := h.symm ▸ (show (∅ : Set ℕ) ∈ (⊥ : Filter ℕ) by simp)
  obtain ⟨b,hb⟩ := he
  obtain ⟨s,hs⟩ := harm_unbounded b
  exact hs.not_ge (hb s fun _ _ h => h)

def shells : Ultrafilter ℕ := Ultrafilter.of harmFilter

theorem shells_top : (shells : Filter ℕ) ≤ atTop := by
  refine (Ultrafilter.of_le harmFilter).trans ?_
  rw [← Filter.map_id (f := harmFilter)]
  change Tendsto id harmFilter atTop
  apply tendsto_atTop.mpr
  intro n
  refine ⟨harm (range n),fun s hs => ?_⟩
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_range.mpr (lt_of_not_ge (hs i hi))
  · intros; positivity

theorem shells_large {p : ℕ → Prop} (hp : ∀ᶠ i in shells, p i) (b : ℝ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, p i) ∧ b < harm s := by
  by_contra! h
  have he : ∀ᶠ i in shells, ¬p i := by
    apply Ultrafilter.of_le harmFilter
    exact ⟨b,fun t ht => h t (fun i hi => not_not.mp (ht i hi))⟩
  obtain ⟨i,hi,hn⟩ := (hp.and he).exists
  exact hn hi

def iter {α β : Type*} (p : Ultrafilter α) (q : Ultrafilter β) : Ultrafilter (α × β) :=
  p.bind (fun x => q.map (Prod.mk x))

theorem iter_eventually {α β : Type*} {p : Ultrafilter α} {q : Ultrafilter β}
    {f : α × β → Prop} :
    (∀ᶠ z in iter p q, f z) ↔ ∀ᶠ x in p, ∀ᶠ y in q, f (x,y) := Iff.rfl

theorem weighted_limit {α : Type*} {p : Ultrafilter α} (e : ℕ → α → ℝ)
    (C : ℝ) (h : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) → 1 ≤ harm s →
      ∀ᶠ a in p, |∑ i ∈ s, 1 / (i:ℝ) * e i a| ≤ C * Real.sqrt (harm s)) :
    Tendsto (fun z : ℕ × α => e z.1 z.2) (iter shells p) (𝓝 0) := by
  have noUpper (f : ℕ → α → ℝ) (ε : ℝ) (hε : 0 < ε)
      (hf : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) → 1 ≤ harm s →
        ∀ᶠ a in p, ∑ i ∈ s, 1 / (i:ℝ) * f i a ≤ C * Real.sqrt (harm s)) :
      ∀ᶠ z : ℕ × α in iter shells p, f z.1 z.2 < ε := by
    by_contra hn
    have he := Ultrafilter.eventually_not.mpr hn
    rw [iter_eventually] at he
    obtain ⟨s,hs,hb⟩ := shells_large (he.and ((eventually_ge_atTop 1).filter_mono shells_top))
      (max 1 ((C/ε)^2))
    have ht := max_lt_iff.mp hb
    have ha : ∀ᶠ a in p, ∀ i ∈ s, ε ≤ f i a :=
      (eventually_all_finset s).mpr (fun i hi => (hs i hi).1.mono fun _ h' => le_of_not_gt h')
    obtain ⟨a,h₁,h₂⟩ := (ha.and (hf s (fun i hi => (hs i hi).2) ht.1.le)).exists
    have hl : harm s * ε ≤ C * Real.sqrt (harm s) := by
      rw [harm,sum_mul]
      exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h₁ i hi)
        (by positivity : 0 ≤ 1/(i:ℝ)))).trans h₂
    have hp : 0 < harm s := zero_lt_one.trans ht.1
    have hh : C < Real.sqrt (harm s) * ε := by
      apply (div_lt_iff₀ hε).mp
      exact (le_abs_self _).trans_lt ((Real.sqrt_sq_eq_abs _).symm.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg _) ht.2))
    have hh' := mul_lt_mul_of_pos_right hh (Real.sqrt_pos.mpr hp)
    nlinarith only [hh',hl,congrArg (fun x => x*ε) (Real.sq_sqrt hp.le)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := noUpper e ε hε (fun s hs h₁ => (h s hs h₁).mono fun _ he => (le_abs_self _).trans he)
  have hl := noUpper (fun i a => -e i a) ε hε (fun s hs h₁ => (h s hs h₁).mono fun a he => by
    simp only [mul_neg,sum_neg_distrib]
    exact (neg_le_abs _).trans he)
  filter_upwards [hu,hl] with z h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨neg_lt.mp h₂,h₁⟩

end OperatorPhaseRetrieval.Three

end

/-! Compact data at the shell limit and the two projections of a pair of shells.
The failure index is shared in both projections. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Filter Topology

abbrev Stage := ℕ × ℕ
abbrev PairStage := ℕ × Stage
def tailIndex := Ultrafilter.of (atTop : Filter ℕ)
def high := iter shells tailIndex
def both := iter shells high
def earlyIndex (w : PairStage) : Stage := (w.1,w.2.2)
def lateIndex (w : PairStage) : Stage := w.2

theorem late_tendsto : Tendsto lateIndex both high := by
  intro s hs
  change ∀ᶠ w : PairStage in iter shells high, lateIndex w ∈ s
  exact iter_eventually.mpr (Eventually.of_forall fun _ => hs)

theorem early_tendsto : Tendsto earlyIndex both high := by
  intro s hs
  change ∀ᶠ w : PairStage in iter shells high, earlyIndex w ∈ s
  have he := iter_eventually.mp (show ∀ᶠ w : Stage in iter shells tailIndex, w ∈ s from hs)
  refine iter_eventually.mpr (he.mono fun i hi => ?_)
  exact iter_eventually.mpr (Eventually.of_forall fun _ => hi)

theorem high_index : Tendsto (fun w : Stage => w.1) high atTop := by
  intro s hs
  change ∀ᶠ w : Stage in iter shells tailIndex, w.1 ∈ s
  exact iter_eventually.mpr ((show ∀ᶠ n in shells, n ∈ s from shells_top hs).mono
    fun _ hi => Eventually.of_forall fun _ => hi)

theorem compact_limit {X ι : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (u : Ultrafilter ι) (f : ι → X) (h : ∀ᶠ i in u, f i ∈ s) :
    ∃ x ∈ s, Tendsto f u (𝓝 x) := by
  obtain ⟨x,hx,he⟩ := hs.ultrafilter_le_nhds' (u.map f) h
  exact ⟨x,hx,he⟩

theorem real_limit {ι : Type*} {u : Ultrafilter ι} {f : ι → ℝ} {a b : ℝ}
    (h : ∀ᶠ i in u, a ≤ f i ∧ f i ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f u (𝓝 x) :=
  compact_limit isCompact_Icc u f h

theorem lift_test {ι : Type*} {F : Filter ι} {p q : ι → ℝ} (h : Tendsto q F (𝓝 0))
    (a : ℝ)
    (hb : ∀ t : ℝ, 1 ≤ t → ∀ᶠ i in F,
      |p i| ≤ t * q i + a * Real.exp (-(2*t^2))) :
    Tendsto p F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun t : ℝ => a * Real.exp (-(2*t^2))) atTop (𝓝 0) := by
    have hu := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ) < 2)
    simpa [Function.comp_def] using
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul a)
  obtain ⟨t,ht₁,ht₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hq : Tendsto (fun i => t * q i) F (𝓝 0) := by simpa using h.const_mul t
  filter_upwards [hb t ht₁,hq.eventually (gt_mem_nhds (half_pos hε))] with i hi hi'
  rw [Real.dist_eq,sub_zero]
  change a * Real.exp (-(2*t^2)) < ε/2 at ht₂
  change t * q i < ε/2 at hi'
  linarith

end OperatorPhaseRetrieval.Three

end

/-! The scales and weights in the finite averaged moment estimate, and
their application to a common terminal prefix. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

namespace Weights
variable {s : Finset ℕ}
def dyadic (hs : ∀ i ∈ s, 1 ≤ i) {r : ℝ} (hr : 0 < r) : Weights s where
  d := Real.sqrt (r/2)
  q := Real.sqrt (1/2)
  hd := by positivity
  hq := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  upper := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  b i := (1 / (i:ℝ)) / (Real.sqrt (r/2) * Real.sqrt (1/2)^i)
  hs := hs
  norm i _ := by rw [abs_of_nonneg (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem dyadic_sq (hs : ∀ i ∈ s, 1 ≤ i) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    ((dyadic hs hr).scale i)^2 = r*(1/2:ℝ)^(i+1) := by
  simp only [scale,dyadic,mul_pow,← pow_mul,Real.sq_sqrt (by positivity : 0 ≤ r/2)]
  rw [mul_comm i 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),pow_succ]
  ring

theorem scale_pos (a : Weights s) (i : ℕ) : 0 < a.scale i :=
  mul_pos a.hd (pow_pos (lt_of_lt_of_le (by norm_num) a.hq) _)

end Weights

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem prefix_prefix {a b : ℝ} (h : a ≤ b) (z : C2) :
    W.pastPart (A.cut a) (W.pastPart (A.cut b) z) = W.pastPart (A.cut a) z := by
  have he : z - W.pastPart (A.cut b) z ∈ (W.past (A.cut a))ᗮ :=
    Submodule.orthogonal_le (W.past_mono (A.mono h)) (Submodule.sub_starProjection_mem_orthogonal z)
  have hh := (W.past (A.cut a)).starProjection_apply_eq_zero_iff.mpr he
  rw [map_sub,sub_eq_zero] at hh
  exact hh.symm

theorem increment_le {a b c : ℝ} (h : b ≤ c) (hab : a ≤ b) (f : C2) :
    ‖W.increment A a b f‖^2 ≤ ‖W.increment A a c f‖^2 := by
  have he := sq_nonneg ‖W.increment A b c f‖
  unfold increment at he ⊢
  rw [past_energy h] at he
  rw [past_energy hab,past_energy (hab.trans h)]
  linarith

theorem intervals_control {s : Finset ℕ} (a : Weights s) (B : Intervals A) {b : ℝ}
    (hb : b ≤ 1) (ht : ∀ i ∈ s, B.a (i+1) ≤ b)
    {f g : C2} (hf : ‖f‖ ≤ 1)
    (he : ∀ i ∈ s, W.pairEnergy A f g 1 - W.pairEnergy A f g (B.a (i+1)) = (a.scale i)^2)
    (hg : ∀ i ∈ s, ‖B.gap W f i‖^2 + ‖B.gap W g i‖^2 = (a.scale i)^2) :
    a.Controlled W B (W.pastPart (A.cut b) f) := by
  have heq (i : ℕ) (hi : i ∈ s) :
      B.gap W (W.pastPart (A.cut b) f) i = B.gap W f i := by
    unfold Intervals.gap increment
    rw [prefix_prefix (ht i hi),prefix_prefix ((B.mono (Nat.le_succ i)).trans (ht i hi))]
  refine ⟨(W.past_norm _ _).trans hf,?_,?_,?_⟩
  · intro i hi
    rw [heq i hi]
    apply le_of_sq_le_sq _ (a.scale_pos _).le
    linarith [hg i hi,sq_nonneg ‖B.gap W g i‖]
  · intro i hi
    rw [heq i hi]
    apply le_of_sq_le_sq _ zero_le_one
    unfold Intervals.gap increment
    rw [past_energy (B.mono (Nat.le_succ i))]
    have hh := pow_le_pow_left₀ (norm_nonneg _)
      ((W.past_norm (A.cut (B.a (i+1))) f).trans hf) 2
    exact (sub_le_self _ (sq_nonneg _)).trans hh
  · intro i hi
    apply le_of_sq_le_sq _ (a.scale_pos _).le
    rw [tail,Intervals.D,prefix_prefix (ht i hi)]
    have hh := he i hi
    rw [energy_diff _ _ ((ht i hi).trans hb)] at hh
    exact (increment_le (W := W) hb (ht i hi) f).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh)

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! Pairs of input signals divided at deterministic geometric energies. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {C : Construction}
namespace Construction
variable (C : Construction)

abbrev gap (a b : ℝ) (f : C2) := C.M.W.increment clockCuts a b f
abbrev energy (f g : C2) (t : ℝ) := C.M.W.pairEnergy clockCuts f g t

theorem measure_energy (i : Fin 3) (f g : C2) (t : ℝ) :
    C.energy (C.U i f) (C.U i g) t = C.energy f g t := by
  change ‖C.M.part t (C.U i f)‖^2 + ‖C.M.part t (C.U i g)‖^2 = _
  rw [← C.time,← C.time,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  rfl

theorem gap_end (a : ℝ) (f : C2) : C.gap a 1 f = f - C.M.part a f := by
  change C.M.part 1 f - C.M.part a f = _
  rw [show C.M.part 1 f = f from C.M.I.past_one f]

end Construction

structure Window (C : Construction) where
  f : C2
  g : C2
  first : ‖f‖ ≤ 1
  second : ‖g‖ ≤ 1
  r : ℝ
  pos : 0 < r
  a : ℕ → ℝ
  inc : StrictMono a
  interval : ∀ i, a i ∈ Set.Icc (0:ℝ) 1
  remain : ∀ i, C.energy f g 1 - C.energy f g (a i) = r*(1/2:ℝ)^i

def scale (r : ℝ) (n : ℕ) := Real.sqrt (r/2) * Real.sqrt (1/2)^n

theorem scale_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < scale r n := by
  unfold scale; positivity

theorem scale_sq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (scale r n)^2 = r*(1/2:ℝ)^(n+1) :=
  Weights.dyadic_sq (s := ∅) (by simp) hr n

theorem scale_decay (r : ℝ) : Tendsto (scale r) atTop (𝓝 0) := by
  have hh : Real.sqrt (1/2) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold scale
  simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.sqrt_nonneg _) hh).const_mul (Real.sqrt (r/2)))

namespace Window
variable (D : Window C)

abbrev lo (n : ℕ) := D.a n
abbrev hi (n : ℕ) := D.a (n+1)
abbrev size (n : ℕ) := scale D.r n
def piece (n : ℕ) (f : C2) := ((D.size n : ℂ)⁻¹) • C.gap (D.lo n) (D.hi n) f
abbrev X (n : ℕ) := D.piece n D.f
abbrev Y (n : ℕ) := D.piece n D.g

theorem ordered (n : ℕ) : D.lo n ≤ D.hi n := (D.inc (Nat.lt_succ_self _)).le
theorem size_pos (n : ℕ) : 0 < D.size n := scale_pos D.pos n

theorem gap_energy (n : ℕ) :
    ‖C.gap (D.lo n) (D.hi n) D.f‖^2 + ‖C.gap (D.lo n) (D.hi n) D.g‖^2 = (D.size n)^2 := by
  have he := energy_diff (W := C.M.W) (A := clockCuts) D.f D.g (D.ordered n)
  change C.energy D.f D.g (D.hi n) - C.energy D.f D.g (D.lo n) = _ at he
  rw [← he,scale_sq D.pos]
  unfold lo hi
  have hh := D.remain (n+1)
  rw [pow_succ] at hh ⊢
  linarith [D.remain n]

theorem tail_energy (n : ℕ) :
    ‖D.f - C.M.part (D.lo n) D.f‖^2 + ‖D.g - C.M.part (D.lo n) D.g‖^2 =
      2 * (D.size n)^2 := by
  rw [← C.gap_end,← C.gap_end,← energy_diff D.f D.g (D.interval n).2,
    D.remain,scale_sq D.pos,pow_succ]
  ring

theorem piece_eq (n : ℕ) (x : C2) : (D.size n:ℂ) • D.piece n x =
    C.gap (D.lo n) (D.hi n) x :=
  smul_inv_smul₀ (by exact_mod_cast (D.size_pos n).ne') _

theorem norm_gap (n : ℕ) (x : C2) :
    ‖C.gap (D.lo n) (D.hi n) x‖ = D.size n * ‖D.piece n x‖ := by
  rw [← D.piece_eq n x,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (D.size_pos n)]

theorem norm_pair (n : ℕ) : ‖D.X n‖^2 + ‖D.Y n‖^2 = 1 := by
  have hh := D.gap_energy n
  rw [D.norm_gap,D.norm_gap,mul_pow,mul_pow,← mul_add] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (D.size_pos n).ne') (hh.trans (mul_one _).symm)

theorem norm_X (n : ℕ) : ‖D.X n‖ ≤ 1 := by nlinarith [D.norm_pair n,sq_nonneg ‖D.Y n‖]
theorem norm_Y (n : ℕ) : ‖D.Y n‖ ≤ 1 := by nlinarith [D.norm_pair n,sq_nonneg ‖D.X n‖]

theorem make {x y : C2} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (he : r ≤ C.energy x y 1 - C.energy x y 0) :
    ∃ D : Window C, D.f = x ∧ D.g = y ∧ D.r = r := by
  obtain ⟨a,ha,ha',h,_⟩ := geometric_cuts
    (C.M.W.words_total clockCuts C.M.b C.M.hb) x y hr he
  exact ⟨⟨x,y,hx,hy,r,hr,a,ha,ha',h⟩,rfl,rfl,rfl⟩

end Window
end OperatorPhaseRetrieval.Three

end

/-! Uniform normalized late tests on arbitrary geometric windows. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {C : Construction}
namespace Construction
variable (C : Construction)

def probe (i : Fin 3) (h : Signal) (x : C2) :=
  contract (C.M.W.letter h) (C.lateArray i x)

theorem probe_bound (i : Fin 3) (h : Signal) (x : C2) :
    ‖C.probe i h x‖ ≤ ‖h‖ * ‖x‖ := by
  refine (contract_norm _ _).trans ?_
  rw [C.M.W.norm_letter]
  exact mul_le_mul_of_nonneg_left ((C.M.I.norm_coeff (C.U i x)).trans_eq
    ((C.U i).norm_map _)) (norm_nonneg _)

theorem probe_smul (i : Fin 3) (h : Signal) (x : C2) (c : ℂ) :
    C.probe i h (c • x) = c • C.probe i h x := by
  change contract _ (C.M.I.coeffL (C.U i (c • x))) = _
  rw [map_smul,map_smul,map_smul]
  rfl

def pre (i : Fin 3) (t : ℝ) (x : C2) := C.M.part t (C.U i x)

theorem pre_bound (i : Fin 3) (t : ℝ) (x : C2) : ‖C.pre i t x‖ ≤ ‖x‖ :=
  (C.M.W.past_norm _ _).trans_eq ((C.U i).norm_map _)

theorem pre_diff (i : Fin 3) (t : ℝ) (x : C2) :
    ‖C.U i x - C.pre i t x‖ = ‖x - C.M.part t x‖ := by
  rw [pre,← C.time,← map_sub,LinearIsometryEquiv.norm_map]

end Construction

structure UnitField (a b : ℝ) where
  x : Signal
  unit : ‖x‖ = 1
  lo : x ∈ (clockCuts.cut a)ᗮ
  hi : x ∈ clockCuts.cut b

def observes (C : Construction) (i : Fin 3) (a : ℝ) (f g x y : C2)
    (ψ : Test normalProduct) (h : Signal) :=
  moment (ψ.act (C.pre i a f)) (ψ.act (C.pre i a g)) (C.probe i h x) (C.probe i h y)

namespace Window
variable (D : Window C)

theorem pre_tail (i : Fin 3) (n : ℕ) :
    ‖C.U i D.f - C.pre i (D.lo n) D.f‖ * ‖C.U i D.g - C.pre i (D.lo n) D.g‖ ≤
      (D.size n)^2 := by
  rw [C.pre_diff,C.pre_diff]
  nlinarith only [D.tail_energy n,
    sq_nonneg (‖D.f - C.M.part (D.lo n) D.f‖ - ‖D.g - C.M.part (D.lo n) D.g‖)]

theorem probe_gap (i : Fin 3) (n : ℕ) (h : Signal) (x : C2) :
    contract (C.M.W.letter h) (C.M.I.coeff
      (C.M.W.increment clockCuts (D.lo n) (D.hi n) (C.U i x))) =
      (D.size n:ℂ) • C.probe i h (D.piece n x) := by
  rw [C.increment]
  change C.probe i h (C.gap (D.lo n) (D.hi n) x) = _
  rw [← D.piece_eq n x]
  exact C.probe_smul _ _ _ _

theorem late_bound (i : Fin 3) (n : ℕ) (h : UnitField (D.lo n) (D.hi n))
    (ψ : Test normalProduct)
    (hp : C.M.W.Based (clockCuts.cut (D.lo n)) (fun ω => (ψ.val ω : ℂ)))
    {t : ℝ} (ht : 1 ≤ t) :
    |observes C i (D.lo n) D.f D.g (D.X n) (D.Y n) ψ h.x| ≤
      4*t*ψ.level*(angular (C.U i D.f) (C.U i D.g) / D.size n + D.size n) +
        12*ψ.level*Real.exp (-(2*t^2)) := by
  have hh := WhiteNoise.late_test C.M.I (D.ordered n) h.unit h.lo h.hi ψ hp ht
    (C.U i D.f) (C.U i D.g)
  dsimp only at hh
  have he (z : C2) (hz : ‖z‖ ≤ 1) : ‖ψ.act (C.pre i (D.lo n) z)‖ ≤ ψ.level :=
    (ψ.act_bound _).trans (mul_le_of_le_one_right ψ.level_nonneg
      ((C.pre_bound _ _ _).trans hz))
  have hg (z : C2) (hz : ‖D.piece n z‖ ≤ 1) :
      ‖C.M.W.increment clockCuts (D.lo n) (D.hi n) (C.U i z)‖ ≤ D.size n := by
    rw [C.increment,LinearIsometryEquiv.norm_map,D.norm_gap]
    exact mul_le_of_le_one_right (D.size_pos n).le hz
  have h₁ := mul_le_mul (he D.f D.first) (hg D.g (D.norm_Y n)) (norm_nonneg _) ψ.level_nonneg
  have h₂ := mul_le_mul (he D.g D.second) (hg D.f (D.norm_X n)) (norm_nonneg _) ψ.level_nonneg
  rw [D.probe_gap i n h.x D.g,D.probe_gap i n h.x D.f,
    inner_smul_right,inner_smul_right,← mul_sub,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,abs_mul,abs_of_pos (D.size_pos _)] at hh
  have hq := D.pre_tail i n
  unfold Construction.pre Model.part at hq h₁ h₂
  apply (mul_le_mul_iff_right₀ (D.size_pos n)).mp
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hq) (by have := ψ.level_nonneg; positivity))
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))).trans_eq ?_)
  have := D.size_pos n
  field_simp
  ring

end Window
end OperatorPhaseRetrieval.Three

end

/-! Uniform sequences of windows for testing an assumed failure of stability. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction}

theorem Window.unit_field (D : Window C) (n : ℕ) :
    Nonempty (UnitField (D.lo n) (D.hi n)) := by
  have hn : ¬ clockCuts.cut (D.hi n) ≤ clockCuts.cut (D.lo n) := by
    intro he
    have hh := le_antisymm he (clockCuts.mono (D.ordered n))
    have hg (x : C2) : C.gap (D.lo n) (D.hi n) x = 0 := by
      unfold Construction.gap WhiteNoise.increment
      rw [hh,sub_self]
    have h := D.gap_energy n
    rw [hg,hg,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
    exact (pow_pos (D.size_pos n) 2).ne h
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (show ¬(clockCuts.cut (D.hi n) : Set Signal) ⊆ clockCuts.cut (D.lo n) from hn)
  let u := x - clockCuts.part x (D.lo n)
  have he : u ≠ 0 := fun h => hx' (Submodule.starProjection_eq_self_iff.mp
    (sub_eq_zero.mp h).symm)
  refine ⟨⟨‖u‖⁻¹ • u,?_,(clockCuts.cut (D.lo n))ᗮ.smul_mem _
    (Submodule.sub_starProjection_mem_orthogonal x), (clockCuts.cut (D.hi n)).smul_mem _
    ((clockCuts.cut (D.hi n)).sub_mem hx
      (clockCuts.mono (D.ordered n) (clockCuts.mem_part _ _)))⟩⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

structure Batch (C : Construction) where
  D : ℕ → Window C
  scale : ℝ
  positive : 0 < scale
  uniform : ∀ k, (D k).r = scale

namespace Batch
variable (B : Batch C)

abbrev x (z : Stage) := (B.D z.2).X z.1
abbrev y (z : Stage) := (B.D z.2).Y z.1
abbrev lo (z : Stage) := (B.D z.2).lo z.1
abbrev hi (z : Stage) := (B.D z.2).hi z.1
abbrev f (z : Stage) := (B.D z.2).f
abbrev g (z : Stage) := (B.D z.2).g
abbrev size (z : Stage) := (B.D z.2).size z.1

theorem size_decay : Tendsto B.size high (𝓝 0) := by
  exact ((scale_decay B.scale).comp high_index).congr'
    (Eventually.of_forall fun z => by simp [size,Window.size,B.uniform])

def Failing : Prop :=
  ∀ k i, angular (C.U i (B.D k).f) (C.U i (B.D k).g) < 1 / ((k:ℝ)+4)

theorem angular_decay (h : B.Failing) (i : Fin 3) :
    Tendsto (fun z : Stage => angular (C.U i (B.f z)) (C.U i (B.g z)) / B.size z) high (𝓝 0) := by
  intro s hs
  change ∀ᶠ z : Stage in high, angular (C.U i (B.f z)) (C.U i (B.g z)) / B.size z ∈ s
  apply iter_eventually.mpr
  apply Eventually.of_forall
  intro n
  have hh : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+4) / Three.scale B.scale n) atTop (𝓝 0) := by
    have hu : Tendsto (fun k : ℕ => (k:ℝ)+4) atTop atTop :=
      tendsto_atTop_mono (fun k => by linarith : ∀ k : ℕ, (k:ℝ) ≤ (k:ℝ)+4) tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hu).div_const (Three.scale B.scale n)
  have he : Tendsto (fun k : ℕ =>
      angular (C.U i (B.D k).f) (C.U i (B.D k).g) / (B.D k).size n) atTop (𝓝 0) := by
    apply squeeze_zero _ _ hh
    · intro k
      exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) ((B.D k).size_pos _).le
    · intro k
      unfold Window.size
      rw [B.uniform]
      exact div_le_div_of_nonneg_right (h k i).le (scale_pos B.positive n).le
  exact (he.mono_left (Ultrafilter.of_le _)) hs

end Batch

theorem batch_of_failure (h : Failure C.U) :
    ∃ B : Batch C, B.Failing ∧ (∀ k, ‖(B.D k).f‖ = 1) ∧ (∀ k, ‖(B.D k).g‖ = 1) ∧
      ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0 := by
  obtain ⟨f,g,hfg⟩ := h
  have he (k : ℕ) : ∃ D : Window C, D.f = f k ∧ D.g = g k ∧ D.r = 1/2 := by
    obtain ⟨hf,hg,ho,h⟩ := hfg k
    have hb := failure_inner ho h
    have hh : 1 / ((k:ℝ)+4) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)+4)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    apply Window.make hf.le hg.le (by norm_num)
    have h₀ : C.energy (f k) (g k) 0 ≤ 1 + ‖⟪f k,g k⟫_ℂ‖ := initial_bound C.M.I hf hg
    have h₁ : C.energy (f k) (g k) 1 = 2 := by
      rw [Construction.energy,pairEnergy,C.M.I.past_one,C.M.I.past_one,hf,hg]
      norm_num
    linarith
  choose D hD using he
  refine ⟨⟨D,1/2,by norm_num,fun k => (hD k).2.2⟩,?_,?_,?_,?_⟩
  · intro k i
    simpa only [(hD k).1,(hD k).2.1] using (hfg k).2.2.2 i
  · exact fun k => (congrArg norm (hD k).1).trans (hfg k).1
  · exact fun k => (congrArg norm (hD k).2.1).trans (hfg k).2.1
  · intro k
    change (⟪(D k).f,(D k).g⟫_ℂ).re = 0
    rw [(hD k).1,(hD k).2.1,(hfg k).2.2.1]

end OperatorPhaseRetrieval.Three

end

/-! The three measured test vectors from one high field and one family
of earlier fields. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {a b : ℝ}

def Test.one : Test normalProduct :=
  ⟨fun _ => 1,1,zero_le_one,measurable_const,Filter.Eventually.of_forall (fun _ => by simp)⟩

theorem Test.one_act (x : C2) : one.act x = x := by
  apply Lp.ext
  filter_upwards [one.act_ae x] with ω h
  rw [h]; simp [Test.one]

theorem Test.one_based (C : Construction) (a : ℝ) :
    C.M.W.Based (clockCuts.cut a) (fun ω => (one.val ω : ℂ)) :=
  ⟨fun _ => (1:ℝ),by fun_prop,EventuallyEq.rfl⟩

namespace UnitField
variable (h : UnitField a b)

def active (C : Construction) (d : Direction) : UnitField a b :=
  ⟨C.M.L.active d h.x,((C.M.L.C.map _).norm_map _).trans h.unit,
    C.M.L.C.future _ h.lo,C.M.L.C.past _ h.hi⟩

def passive {c d : ℝ} (C : Construction) (j : Cell) (w : UnitField c d) : UnitField a b where
  x := C.M.L.passive j h.x w.x
  unit := by
    rw [LabelSystem.passive,LinearIsometry.norm_map,C.M.L.pack.norm_send,h.unit,w.unit,one_mul]
  lo := C.M.L.C.future _ (C.M.L.pack.future h.lo _)
  hi := C.M.L.C.past _ (C.M.L.pack.past h.hi _)

theorem passive_gram {c d u v : ℝ} (C : Construction) (j : Cell)
    (w : UnitField c d) (z : UnitField u v) :
    ⟪(h.passive C j w).x,(h.passive C j z).x⟫_ℝ = ⟪w.x,z.x⟫_ℝ := by
  simp only [passive,LabelSystem.passive,LinearIsometry.inner_map_map,C.M.L.pack.gram,
    real_inner_self_eq_norm_sq,h.unit,one_pow,one_mul]

end UnitField

namespace Window
variable (D : Window C)

abbrev Fields := ∀ n, UnitField (D.lo n) (D.hi n)
def fields : D.Fields := fun n => Classical.choice (D.unit_field n)

theorem orth_fields (w : D.Fields) {i j : ℕ} (h : i ≠ j) : ⟪(w i).x,(w j).x⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (clockCuts.cut (D.lo j)).inner_right_of_mem_orthogonal
      (clockCuts.mono (D.inc.monotone h) (w i).hi) (w j).lo
  · exact (clockCuts.cut (D.lo i)).inner_left_of_mem_orthogonal
      (clockCuts.mono (D.inc.monotone h) (w j).hi) (w i).lo

def level (n : ℕ) := max 1 (Real.sqrt n)

def intervals (w : D.Fields) : Intervals clockCuts where
  a := D.a
  mono := D.inc.monotone
  x n := (w n).x
  unit n := (w n).unit
  lo n := (w n).lo
  hi n := (w n).hi
  t := level
  ht _ := le_max_left _ _

theorem interval_level (w : D.Fields) {n : ℕ} (hn : 1 ≤ n) :
    (D.intervals w).t n = Real.sqrt n :=
  max_eq_right (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

theorem test_based (w : D.Fields) {n : ℕ} {a : ℝ} (h : D.hi n ≤ a) :
    C.M.W.Based (clockCuts.cut a)
      (fun ω => (((D.intervals w).m C.M.W n).val ω : ℂ)) := by
  have hh := clockCuts.mono h (w n).hi
  exact (C.M.W.small_based hh _ ((D.intervals w).level n)).congr (C.M.W.small_ae _ _ _)

end Window
end OperatorPhaseRetrieval.Three

end

/-! Any bounded test at the beginning of a late shell has a vanishing
mixed moment. Its field and multiplier can depend on both indices. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction}
namespace Batch
variable (B : Batch C)

def Quiet (f g x y : Stage → C2) : Prop :=
  ∀ (i : Fin 3) (h : ∀ z, UnitField (B.lo z) (B.hi z))
    (ψ : Stage → Test normalProduct) (K : ℝ), 0 ≤ K →
    (∀ᶠ z in high, (ψ z).level ≤ K) →
    (∀ᶠ z in high, C.M.W.Based (clockCuts.cut (B.lo z)) (fun ω => ((ψ z).val ω : ℂ))) →
    Tendsto (fun z => observes C i (B.lo z) (f z) (g z) (x z) (y z) (ψ z) (h z).x) high (𝓝 0)

theorem quiet (hB : B.Failing) : B.Quiet B.f B.g B.x B.y := by
  intro i h ψ K hk hK hp
  have ht := ((B.angular_decay hB i).add B.size_decay).const_mul (4*K)
  simp only [zero_add,mul_zero] at ht
  apply lift_test ht (12*K)
  intro t h₁
  filter_upwards [hK,hp] with z h₂ h₃
  have he := (B.D z.2).late_bound i z.1 (h z) (ψ z) h₃ h₁
  have hm : 0 ≤ angular (C.U i (B.f z)) (C.U i (B.g z)) :=
    integral_nonneg (fun _ => abs_nonneg _)
  have hn := (B.D z.2).size_pos z.1
  have hw : 0 ≤ angular (C.U i (B.f z)) (C.U i (B.g z)) / B.size z + B.size z :=
    add_nonneg (div_nonneg hm hn.le) hn.le
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 4*t)) hw
  refine he.trans (add_le_add (hh.trans_eq ?_) ?_)
  · ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      (Real.exp_pos _).le

theorem tails (z : Stage) : ‖B.f z - C.M.part (B.lo z) (B.f z)‖ ≤ 2*B.size z ∧
    ‖B.g z - C.M.part (B.lo z) (B.g z)‖ ≤ 2*B.size z := by
  have h := (B.D z.2).tail_energy z.1
  change ‖B.f z - C.M.part (B.lo z) (B.f z)‖^2 +
    ‖B.g z - C.M.part (B.lo z) (B.g z)‖^2 = 2*(B.size z)^2 at h
  have hn : 0 < B.size z := (B.D z.2).size_pos z.1
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    nlinarith only [h,sq_nonneg ‖B.f z - C.M.part (B.lo z) (B.f z)‖,
      sq_nonneg ‖B.g z - C.M.part (B.lo z) (B.g z)‖,sq_nonneg (B.size z)]

theorem tail_limit :
    Tendsto (fun z => ‖B.f z - C.M.part (B.lo z) (B.f z)‖) high (𝓝 0) ∧
    Tendsto (fun z => ‖B.g z - C.M.part (B.lo z) (B.g z)‖) high (𝓝 0) := by
  have ht := B.size_decay.const_mul 2
  rw [mul_zero] at ht
  exact ⟨squeeze_zero (fun _ => norm_nonneg _) (fun z => (B.tails z).1) ht,
    squeeze_zero (fun _ => norm_nonneg _) (fun z => (B.tails z).2) ht⟩

end Batch
end OperatorPhaseRetrieval.Three

end
