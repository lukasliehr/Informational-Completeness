import OperatorPhaseRetrieval.Three.Duality

/-! A bounded sequence of contracted coefficients decorrelates from every bounded
vector independent of the shell index when its two-shell correlations vanish. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
namespace GroupOne

open Finset

/-- Select any prescribed number of shells at one common failure index. -/
theorem select (m : ℕ) {P : Stage → Prop} {R : PairStage → Prop}
    (hP : ∀ᶠ z in high, P z) (hR : ∀ᶠ z in both, R z) :
    ∃ (s : Finset ℕ) (k : ℕ), s.card = m ∧ (∀ n ∈ s, P (n,k)) ∧
      ∀ n ∈ s, ∀ j ∈ s, n < j → R (n,j,k) := by
  induction m generalizing P with
  | zero => exact ⟨∅,0,by simp⟩
  | succ m ih =>
    obtain ⟨n,hp,hr⟩ := ((iter_eventually.mp hP).and (iter_eventually.mp hR)).exists
    have hh : ∀ᶠ z : Stage in high, P (n,z.2) :=
      iter_eventually.mpr (Eventually.of_forall fun _ => hp)
    obtain ⟨s,k,hs,hu,hv⟩ := ih
      (hP.and (hh.and (hr.and (high_index.eventually (eventually_gt_atTop n)))))
    by_cases he : s = ∅
    · obtain ⟨l,hl⟩ := hp.exists
      subst s
      exact ⟨{n},l,by simp [← hs,hl]⟩
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
    have hn : n ∉ s := fun h => lt_irrefl n (hu _ h).2.2.2
    refine ⟨insert n s,k,by rw [card_insert_of_notMem hn,hs],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact (hu a ha).2.1
      · exact (hu i hi).1
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl | hj'
      · rcases mem_insert.mp hi with rfl | hi
        · exact (lt_irrefl _ hij).elim
        · exact (not_lt_of_ge hij.le (hu i hi).2.2.2).elim
      rcases mem_insert.mp hi with rfl | hi
      · exact (hu j hj').2.2.1
      · exact hv i hi j hj' hij

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem decorrelate {v : Stage → E} {x : ℕ → E} {b K : ℝ}
    (hb : ∀ᶠ z in high, ‖v z‖ ≤ b) (hK : ∀ k, ‖x k‖ ≤ K)
    (hc : Tendsto (fun z => (⟪v (earlyIndex z),v (lateIndex z)⟫_ℂ).re) both (𝓝 0)) :
    Tendsto (fun z : Stage => (⟪x z.2,v z⟫_ℂ).im) high (𝓝 0) := by
  have hn : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨a,_,ha⟩ := real_limit (u := high) (f := fun z => (⟪x z.2,v z⟫_ℂ).im)
    (a := -(K*b)) (b := K*b) (by
      filter_upwards [hb] with z hz
      exact abs_le.mp ((Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hK _) hz (norm_nonneg _) hn))))
  have ht : Tendsto (fun m : ℕ => 1 / (m:ℝ) + K * Real.sqrt (b^2 / (m:ℝ) + 1 / (m:ℝ)))
      atTop (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hv := (tendsto_const_nhds (x := b^2)).div_atTop tendsto_natCast_atTop_atTop
    simpa using hu.add ((hv.add hu).sqrt.const_mul K)
  have he : |a| ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with m hm
    let δ := 1 / (m:ℝ)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨s,k,hs,hp,hr⟩ := select m
      (hb.and (Metric.tendsto_nhds.mp ha δ hd)) (hc.eventually (gt_mem_nhds hd))
    have hr' (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≠ j) :
        (⟪v (i,k),v (j,k)⟫_ℂ).re ≤ δ := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact le_of_lt (hr i hi j hj h)
      · rw [← inner_conj_symm,Complex.conj_re]
        exact le_of_lt (hr j hj i hi h)
    have hp' (i) (hi : i ∈ s) : |1 * (-a) + (⟪x k,v (i,k)⟫_ℂ).im| ≤ δ := by
      rw [one_mul,add_comm,← sub_eq_add_neg,← Real.dist_eq]
      exact (hp i hi).2.le
    have hh := mean_test s (by omega) (fun i => v (i,k)) (x k) hd.le
      (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hp i hi).1 2)
      hr' (fun _ => 1) (c := 1) (fun _ _ => le_rfl) hp'
    rw [abs_neg,one_mul,hs] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hK _) (Real.sqrt_nonneg _)))
  exact (abs_nonpos_iff.mp he) ▸ ha

end GroupOne
end OperatorPhaseRetrieval.Three

end

/-! Continuity estimates for variable tests and varying row factors. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
namespace GroupOne

variable {ι E : Type*} [NormedAddCommGroup E] {F : Filter ι}

def Near (F : Filter ι) (x y : ι → E) := Tendsto (fun z => ‖x z - y z‖) F (𝓝 0)

namespace Near
variable {x y u v : ι → E}

theorem refl (F : Filter ι) (x : ι → E) : Near F x x := by
  simp [Near,tendsto_const_nhds]

theorem symm (h : Near F x y) : Near F y x := by
  unfold Near at *
  simpa only [norm_sub_rev (x _) (y _)] using h

theorem trans (h : Near F x y) (k : Near F y v) : Near F x v := by
  unfold Near at *
  apply squeeze_zero (fun _ => norm_nonneg _) (fun z => norm_sub_le_norm_sub_add_norm_sub
    (x z) (y z) (v z))
  simpa only [zero_add] using h.add k

theorem comp {κ : Type*} {G : Filter κ} {f : κ → ι} (h : Near F x y)
    (hf : Tendsto f G F) : Near G (fun z => x (f z)) (fun z => y (f z)) :=
  by
    unfold Near at *
    exact h.comp hf

theorem bound {K : ℝ} (h : Near F x y) (hb : ∀ᶠ z in F, ‖x z‖ ≤ K) :
    ∀ᶠ z in F, ‖y z‖ ≤ K + 1 := by
  unfold Near at h
  filter_upwards [hb,h.eventually (gt_mem_nhds zero_lt_one)] with z hz he
  rw [add_comm]
  exact (norm_le_norm_sub_add (y z) (x z)).trans (add_le_add
    (by rw [norm_sub_rev]; exact le_of_lt he) hz)

theorem add (h : Near F x y) (k : Near F u v) :
    Near F (fun z => x z + u z) (fun z => y z + v z) := by
  unfold Near at *
  have ht := h.add k
  rw [zero_add] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem sub (h : Near F x y) (k : Near F u v) :
    Near F (fun z => x z - u z) (fun z => y z - v z) := by
  unfold Near at *
  have ht := h.add k
  rw [zero_add] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

theorem smul [NormedSpace ℂ E] (h : Near F x y) (a : ℂ) :
    Near F (fun z => a • x z) (fun z => a • y z) := by
  unfold Near at *
  simp only [← smul_sub,norm_smul]
  simpa only [mul_zero] using h.const_mul ‖a‖

theorem act {x y : ι → C2} (h : Near F x y) (ψ : ι → Test normalProduct)
    (hp : ∀ z, (ψ z).level = 1) :
    Near F (fun z => (ψ z).act (x z)) (fun z => (ψ z).act (y z)) := by
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro z
  rw [← Test.act_sub]
  exact ((ψ z).act_bound _).trans_eq (by rw [hp,one_mul])

theorem inner_pair [InnerProductSpace ℂ E] (h : Near F x y) (k : Near F u v)
    {A B : ℝ} (hx : ∀ᶠ z in F, ‖x z‖ ≤ A) (hu : ∀ᶠ z in F, ‖u z‖ ≤ B) :
    Near F (fun z => ⟪x z,u z⟫_ℂ) (fun z => ⟪y z,v z⟫_ℂ) := by
  have hy := h.bound hx
  unfold Near at *
  have ht := (h.mul_const B).add (k.const_mul (A+1))
  rw [zero_mul,mul_zero,zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [hu,hy] with z h₁ h₂
  rw [show ⟪x z,u z⟫_ℂ - ⟪y z,v z⟫_ℂ =
    ⟪x z - y z,u z⟫_ℂ + ⟪y z,u z-v z⟫_ℂ by rw [inner_sub_left,inner_sub_right]; ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))))

theorem im_zero {x y : ι → ℂ} (h : Near F x y)
    (hx : Tendsto (fun z => (x z).im) F (𝓝 0)) :
    Tendsto (fun z => (y z).im) F (𝓝 0) := by
  have ht : Tendsto (fun z => (x z - y z).im) F (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => Complex.abs_im_le_norm _) h
  simpa only [Complex.sub_im,sub_sub_cancel,sub_zero] using hx.sub ht

theorem transfer [InnerProductSpace ℂ E] {a b c d : ι → E}
    (hx : Near F x a) (hy : Near F y b) (hu : Near F u c) (hv : Near F v d)
    {A B : ℝ} (h₁ : ∀ z, ‖x z‖ ≤ A) (h₂ : ∀ z, ‖y z‖ ≤ A)
    (h₃ : ∀ z, ‖u z‖ ≤ B) (h₄ : ∀ z, ‖v z‖ ≤ B)
    (ht : Tendsto (fun z => moment (x z) (y z) (u z) (v z)) F (𝓝 0)) :
    Tendsto (fun z => moment (a z) (b z) (c z) (d z)) F (𝓝 0) :=
  ((hx.inner_pair hv (Eventually.of_forall h₁) (Eventually.of_forall h₄)).sub
    (hy.inner_pair hu (Eventually.of_forall h₂) (Eventually.of_forall h₃))).im_zero ht

end Near
end GroupOne
end OperatorPhaseRetrieval.Three

end

/-! Normalized real directions for the two quadratures of a positive label. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
namespace GroupOne

structure Axis where
  p : Stage → Signal
  q : Stage → Signal
  hp : UnitBound p
  hq : UnitBound q

namespace Axis
variable (A : Axis) (M : Model)

def field (z : Stage) := M.realLabel true (A.p z) (A.q z)
def vec (z : Stage) := M.axis true (A.p z) (A.q z)

theorem field_bound (z : Stage) : ‖A.field M z‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  simp only [LabelSystem.active,LinearIsometry.norm_map]
  linarith [A.hp z,A.hq z]

theorem vec_bound (z : Stage) : ‖A.vec M z‖ ≤ 2 := by
  change ‖M.W.letter (A.field M z)‖ ≤ 2
  rw [M.W.norm_letter]
  exact A.field_bound M z

theorem unit_inner (x : C2) : ⟪unitVec x,x⟫_ℂ = (‖x‖:ℂ) := by
  rw [unitVec,inner_smul_left,map_inv₀,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
  change ((‖x‖:ℂ)⁻¹) * (‖x‖:ℂ)^2 = (‖x‖:ℂ)
  by_cases h : (‖x‖:ℂ) = 0
  · simp [h]
  · rw [sq,inv_mul_cancel_left₀ h]

theorem axes {d : Stage → C2} (hd : ∀ z, d z ∈ M.positive true) :
    ∃ A B : Axis, ∀ z, ⟪A.vec M z,d z⟫_ℂ = (‖d z‖:ℂ)/2 ∧
      ⟪B.vec M z,d z⟫_ℂ = (‖d z‖:ℂ)/2 * Complex.I := by
  have hp (z) : unitVec (d z) ∈ M.positive true := (pair_in (hd z) (hd z)).1
  obtain ⟨p,q,r,s,he,hp',hq,hr,hs⟩ :=
    uniform_quadratures _ hp (fun _ => unitVec_le _)
  refine ⟨⟨p,q,hp',hq⟩,⟨r,s,hr,hs⟩,fun z => ?_⟩
  have ha := unit_inner (d z)
  have hb : ⟪bar (unitVec (d z)),d z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (M.pos_neg true (hd z) (M.bar_pos _ (hp z)))
  rw [he,inner_add_left,inner_smul_left,Complex.conj_I] at ha
  rw [he,map_add,bar_smul,M.axis_bar,M.axis_bar,inner_add_left,inner_smul_left,
    starRingEnd_self_apply] at hb
  dsimp only [vec]
  constructor
  · linear_combination ha/2 + hb/2
  · linear_combination Complex.I/2 * ha - Complex.I/2 * hb +
      ⟪M.axis true (r z) (s z),d z⟫_ℂ * Complex.I_sq

theorem exists_phase {d : Stage → C2} (hd : ∀ z, d z ∈ M.positive true)
    {t : ℂ} (ht : t = 1 ∨ t = Complex.I) :
    ∃ A : Axis, ∀ z, ⟪A.vec M z,d z⟫_ℂ = (‖d z‖:ℂ)/2 * t := by
  obtain ⟨A,B,h⟩ := axes M hd
  rcases ht with rfl | rfl
  · exact ⟨A,fun z => by rw [mul_one]; exact (h z).1⟩
  · exact ⟨B,fun z => (h z).2⟩

variable (C : Construction) (i : Fin 3)
def read (z : Stage) (x : C2) := contract (A.vec C.M z) (C.array i true x)
def noise (z : Stage) (w : C.M.data) :=
  contract (A.vec C.M z) ((C.centeredMap i true).map w)

theorem mean_noise (z : Stage) (w : C.M.data) : ⟪vacuum,A.noise C i z w⟫_ℂ = 0 :=
  C.centered_mean i true w (A.field C.M z)

theorem read_eq (z : Stage) (x : C2) : A.read C i z x = C.probe i (A.field C.M z) x := by
  rw [read,vec,C.M.axis_add,contract_add_left,field,Model.realLabel,C.probe_add]
  exact congrArg₂ (· + ·) (C.contract_array i true false x (A.p z))
    (C.contract_array i true true x (A.q z))

theorem read_bound (z : Stage) {x : C2} (hx : ‖x‖ ≤ 1) : ‖A.read C i z x‖ ≤ 2 := by
  rw [A.read_eq]
  exact (C.probe_bound _ _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans
    (A.field_bound _ _))

variable {C i} {B : Batch C}

theorem cross (hB : B.Failing) (i : Fin 3) :
    Tendsto (fun z => moment
      (A.read C i (earlyIndex z) (B.x (earlyIndex z)))
      (A.read C i (earlyIndex z) (B.y (earlyIndex z)))
      (A.read C i (lateIndex z) (B.x (lateIndex z)))
      (A.read C i (lateIndex z) (B.y (lateIndex z)))) both (𝓝 0) :=
  entry_axis (B.compare_self hB) B.localX B.localY i true A.hp A.hq
    (c := fun z => A.p (earlyIndex z)) (d := fun z => A.q (earlyIndex z))
    (fun _ => A.hp _) (fun _ => A.hq _)

theorem quiet (hB : B.Failing) (i : Fin 3) (ψ : Stage → Test normalProduct)
    (hu : ∀ z, (ψ z).level = 1)
    (hp : ∀ᶠ z in high, C.M.W.Based (clockCuts.cut (B.lo z)) (fun ω => ((ψ z).val ω : ℂ))) :
    Tendsto (fun z => moment
      ((ψ z).act (C.pre i (B.lo z) (B.f z)))
      ((ψ z).act (C.pre i (B.lo z) (B.g z)))
      (A.read C i z (B.x z)) (A.read C i z (B.y z))) high (𝓝 0) := by
  choose v r hr hr' he using fun z : Stage =>
    (B.D z.2).direction z.1 (A.field C.M z)
  have hb := B.quiet hB i v ψ 1 zero_le_one (Eventually.of_forall fun z => (hu z).le) hp
  apply scalar_tendsto_zero 2 hb
  intro z
  have ha (x : Stage → C2) (hx : Local B x) :
      A.read C i z (x z) = (r z:ℂ) • C.probe i (v z).x (x z) := by
    rw [A.read_eq,C.probe_local _ _ (hx z)]
    exact (congrArg (fun t => C.probe i t (x z)) (he z)).trans (C.probe_scale _ _ _ _)
  rw [ha B.x B.localX,ha B.y B.localY,moment_scale_right,abs_mul,abs_of_nonneg (hr z)]
  exact mul_le_mul_of_nonneg_right ((hr' z).trans (A.field_bound _ _)) (abs_nonneg _)

end Axis
end GroupOne
end OperatorPhaseRetrieval.Three

end

/-! Factor the two contracted columns and use the cross moment to recover
the real correlation of the centered factors. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
namespace GroupOne

def column (c : ℂ) (r : ℝ) (a : ℂ) (v : C2) := (c * r) • vacuum + a • v

variable {C : Construction} {B : Batch C} {i : Fin 3} {A : Axis}
  {a b t : ℂ} {r : ℝ} {d x v : Stage → C2} {l : ℝ} {w : Stage → C.M.data}

theorem det_near (hA : ∀ z, ⟪A.vec C.M z,d z⟫_ℂ = (‖d z‖:ℂ)/2 * t)
    (hl : Tendsto (fun z => ‖d z‖) high (𝓝 l))
    (hQ : Near high (fun z => C.Q i true (x z)) (fun z => (r:ℂ) • d z))
    (hN : Tendsto (fun z => ‖C.N i true (x z)‖) high (𝓝 0)) :
    Near high (fun z => ⟪A.vec C.M z,C.Q i true (x z) + C.N i true (x z)⟫_ℂ • vacuum)
      (fun _ => (((l/2:ℝ):ℂ) * t * r) • vacuum) := by
  have hh : Near high (fun z => C.Q i true (x z) + C.N i true (x z))
      (fun z => (r:ℂ) • d z) := by
    have hn : Near high (fun z => C.N i true (x z)) (fun _ => 0) := by
      simpa only [Near,sub_zero] using hN
    simpa only [add_zero] using hQ.add hn
  apply Near.trans (y := fun z => ⟪A.vec C.M z,(r:ℂ) • d z⟫_ℂ • vacuum)
  · unfold Near at *
    have ht := hh.const_mul 2
    rw [mul_zero] at ht
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro z
    rw [← sub_smul,norm_smul,norm_vacuum,mul_one,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A.vec_bound _ _) (norm_nonneg _))
  · have hh' := (((Complex.continuous_ofReal.tendsto l).comp hl).div_const 2).mul_const t
    have ht := (hh'.mul_const (r:ℂ)).smul (tendsto_const_nhds (x := vacuum))
    apply tendsto_iff_norm_sub_tendsto_zero.mp
    simpa only [Function.comp_def,inner_smul_right,hA,Complex.ofReal_div,Complex.ofReal_ofNat,
      mul_comm (r:ℂ)] using ht

theorem map_close {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : Stage → E →L[ℂ] F)
    (hL : ∀ z y, ‖L z y‖ ≤ 2 * ‖y‖) {u v : Stage → E}
    (h : Near high u (fun z => a • v z)) :
    Near high (fun z => L z (u z)) (fun z => a • L z (v z)) := by
  unfold Near at *
  have ht := h.const_mul 2
  rw [mul_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  dsimp only
  rw [← map_smul,← map_sub]
  exact hL _ _

theorem random_near (A : Axis)
    (hw : Near high (fun z => C.M.u (i,true) (x z)) (fun z => a • w z)) :
    Near high (fun z => contract (A.vec C.M z) (C.stochastic i true (x z)))
      (fun z => a • A.noise C i z (w z)) := by
  let L (z : Stage) : C.M.data →L[ℂ] C2 :=
    (contract (A.vec C.M z)).comp (C.centeredMap i true).map
  have hL (z y) : ‖L z y‖ ≤ 2 * ‖y‖ :=
    (contract_norm (A.vec C.M z) ((C.centeredMap i true).map y)).trans
      (mul_le_mul (A.vec_bound _ _) ((C.centeredMap i true).bound y)
        (norm_nonneg _) (by norm_num))
  exact map_close L hL hw

theorem column_near (hA : ∀ z, ⟪A.vec C.M z,d z⟫_ℂ = (‖d z‖:ℂ)/2 * t)
    (hl : Tendsto (fun z => ‖d z‖) high (𝓝 l))
    (hQ : Near high (fun z => C.Q i true (x z)) (fun z => (r:ℂ) • d z))
    (hN : Tendsto (fun z => ‖C.N i true (x z)‖) high (𝓝 0))
    (hw : Near high (fun z => C.M.u (i,true) (x z)) (fun z => a • w z)) :
    Near high (fun z => A.read C i z (x z))
      (fun z => column (((l/2:ℝ):ℂ) * t) r a (A.noise C i z (w z))) := by
  simp only [Axis.read,Construction.array,map_add,contract_tens]
  exact (det_near hA hl hQ hN).add (random_near A hw)

variable {c : ℂ} {q : ℝ × ℝ}

theorem noise_bound (hB : B.Failing) (ha : a ≠ 0)
    (hx : Near high (fun z => A.read C i z (B.x z)) (fun z => column c r a (v z))) :
    ∃ b : ℝ, ∀ᶠ z in high, ‖v z‖ ≤ b := by
  refine ⟨(2+1+‖(c*r) • vacuum‖) / ‖a‖,?_⟩
  have hh := hx.bound (Eventually.of_forall (fun z =>
    A.read_bound C i z ((B.compare_self hB).unitX z)))
  filter_upwards [hh] with z hz
  rw [le_div_iff₀ (norm_pos_iff.mpr ha),mul_comm,← norm_smul]
  have he := norm_sub_le (column c r a (v z)) ((c*r) • vacuum)
  rw [column,add_sub_cancel_left] at he
  exact he.trans (add_le_add hz le_rfl)

theorem correlations (hB : B.Failing) (hab : a * Complex.I * star b - b * Complex.I * star a ≠ 0)
    (hp : ∀ z, ⟪vacuum,v z⟫_ℂ = 0)
    (hx : Near high (fun z => A.read C i z (B.x z)) (fun z => column c q.1 a (v z)))
    (hy : Near high (fun z => A.read C i z (B.y z)) (fun z => column c q.2 b (v z))) :
    Tendsto (fun z => (⟪v (earlyIndex z),v (lateIndex z)⟫_ℂ).re) both (𝓝 0) := by
  have xb (z) := A.read_bound C i z ((B.compare_self hB).unitX z)
  have yb (z) := A.read_bound C i z ((B.compare_self hB).unitY z)
  have ht := Near.transfer (hx.comp early_tendsto) (hy.comp early_tendsto)
    (hx.comp late_tendsto) (hy.comp late_tendsto)
    (fun _ => xb _) (fun _ => yb _) (fun _ => xb _) (fun _ => yb _) (A.cross hB i)
  have he := ht.div_const (phaseCoefficient a b)
  simp only [column,factor_moment vacuum _ _ (hp _) (hp _),zero_div,
    mul_div_cancel_left₀ _ (phaseCoefficient_ne hab)] at he
  exact he

end GroupOne
end OperatorPhaseRetrieval.Three

end

/-! Fix the multiplier at the start of an earlier shell. This permits testing
at all later shells and does not require continuity of the sign function. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
namespace GroupOne

variable {C : Construction} (B : Batch C) (i : Fin 3)

def first (z : Stage) := C.pre i (B.lo z) (B.f z)
def second (z : Stage) := C.pre i (B.lo z) (B.g z)
def preRow (q : ℝ × ℝ) (z : Stage) := combination q (first B i z) (second B i z)
def sign (q : ℝ × ℝ) (t : ℂ) (z : Stage) := quadrature t (preRow B i q z)

theorem first_bound (z : Stage) : ‖first B i z‖ ≤ 1 :=
  (C.pre_bound _ _ _).trans (B.D z.2).first

theorem second_bound (z : Stage) : ‖second B i z‖ ≤ 1 :=
  (C.pre_bound _ _ _).trans (B.D z.2).second

theorem first_near : Near high (fun z => C.U i (B.f z)) (first B i) := by
  simp only [Near,first,C.pre_diff]
  exact B.tail_limit.1

theorem second_near : Near high (fun z => C.U i (B.g z)) (second B i) := by
  simp only [Near,second,C.pre_diff]
  exact B.tail_limit.2

theorem pair_near :
    Near both (fun z => first B i (lateIndex z)) (fun z => first B i (earlyIndex z)) ∧
    Near both (fun z => second B i (lateIndex z)) (fun z => second B i (earlyIndex z)) :=
  ⟨((first_near B i).symm.comp late_tendsto).trans ((first_near B i).comp early_tendsto),
    ((second_near B i).symm.comp late_tendsto).trans ((second_near B i).comp early_tendsto)⟩

theorem sign_based (q : ℝ × ℝ) (t : ℂ) (z : Stage) :
    C.M.W.Based (clockCuts.cut (B.lo z)) (fun ω => ((sign B i q t z).val ω : ℂ)) := by
  let V := C.M.W.past (clockCuts.cut (B.lo z))
  have hf : first B i z ∈ V := (V.orthogonalProjectionOnto (C.U i (B.f z))).property
  have hg : second B i z ∈ V := (V.orthogonalProjectionOnto (C.U i (B.g z))).property
  have hh : preRow B i q z ∈ V := V.sub_mem (V.smul_mem _ hf) (V.smul_mem _ hg)
  exact quadrature_based ((C.M.W.mem_past _ _).mp hh) t

theorem sign_norm (q : ℝ × ℝ) (t : ℂ) (z : Stage) {x : C2} (hx : ‖x‖ ≤ 1) :
    ‖(sign B i q t z).act x‖ ≤ 1 :=
  ((sign B i q t z).act_bound _).trans ((one_mul _).trans_le hx)

variable {B i} (A : Axis) (q : ℝ × ℝ) (t : ℂ)

theorem earlier_quiet (hB : B.Failing) (i : Fin 3) :
    Tendsto (fun z => moment
      ((sign B i q t (earlyIndex z)).act (first B i (lateIndex z)))
      ((sign B i q t (earlyIndex z)).act (second B i (lateIndex z)))
      (A.read C i (lateIndex z) (B.x (lateIndex z)))
      (A.read C i (lateIndex z) (B.y (lateIndex z)))) both (𝓝 0) := by
  intro s hs
  apply iter_eventually.mpr
  apply Eventually.of_forall
  intro n
  have hp : ∀ᶠ z : Stage in high, C.M.W.Based (clockCuts.cut (B.lo z))
      (fun ω => ((sign B i q t (n,z.2)).val ω : ℂ)) := by
    filter_upwards [(B.compare_self hB).order n] with z hz
    exact (sign_based B i q t (n,z.2)).mono
      (clockCuts.mono (((B.D z.2).ordered n).trans hz))
  exact A.quiet hB i (fun z : Stage => sign B i q t (n,z.2)) (fun _ => rfl) hp hs

variable {A q t} {a b c : ℂ} {v : Stage → C2}

theorem tested (hB : B.Failing) (t : ℂ)
    (hx : Near high (fun z => A.read C i z (B.x z)) (fun z => column c q.1 a (v z)))
    (hy : Near high (fun z => A.read C i z (B.y z)) (fun z => column c q.2 b (v z))) :
    Tendsto (fun z => moment
      ((sign B i q t (earlyIndex z)).act (first B i (earlyIndex z)))
      ((sign B i q t (earlyIndex z)).act (second B i (earlyIndex z)))
      (column c q.1 a (v (lateIndex z))) (column c q.2 b (v (lateIndex z)))) both (𝓝 0) := by
  let ψ := fun z => sign B i q t (earlyIndex z)
  have he (z) : (ψ z).level = 1 := rfl
  exact Near.transfer ((pair_near B i).1.act ψ he) ((pair_near B i).2.act ψ he)
    (hx.comp late_tendsto) (hy.comp late_tendsto)
    (fun z => sign_norm B i q t (earlyIndex z) (first_bound B i (lateIndex z)))
    (fun z => sign_norm B i q t (earlyIndex z) (second_bound B i (lateIndex z)))
    (fun z => A.read_bound C i _ ((B.compare_self hB).unitX (lateIndex z)))
    (fun z => A.read_bound C i _ ((B.compare_self hB).unitY (lateIndex z)))
    (earlier_quiet A q t hB i)

theorem prefix_near (B : Batch C) (i : Fin 3) (q : ℝ × ℝ) :
    Near high (fun z => C.U i (combination q (B.f z) (B.g z))) (preRow B i q) := by
  simp only [combination,map_sub,map_smul]
  exact ((first_near B i).smul (q.2:ℂ)).sub ((second_near B i).smul (q.1:ℂ))

end GroupOne
end OperatorPhaseRetrieval.Three

end

/-! Average out the centered term and retain the quadrature of the prefix. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
namespace GroupOne

def randomRow (a b : ℂ) (x y : C2) := conj b • x - conj a • y

theorem random_bound (a b : ℂ) {x y : C2} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖randomRow a b x y‖ ≤ ‖b‖ + ‖a‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,RCLike.norm_conj,RCLike.norm_conj]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx)
    (mul_le_of_le_one_right (norm_nonneg _) hy)

theorem act_smul (ψ : Test normalProduct) (a : ℂ) (z : C2) :
    ψ.act (a • z) = a • ψ.act z := by
  apply Lp.ext
  filter_upwards [ψ.act_ae (a • z),Lp.coeFn_smul a (ψ.act z),ψ.act_ae z,
    Lp.coeFn_smul a z] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,h₃,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem act_combination (ψ : Test normalProduct) (q : ℝ × ℝ) (x y : C2) :
    ψ.act (combination q x y) = combination q (ψ.act x) (ψ.act y) := by
  rw [combination,ψ.act_sub,act_smul,act_smul]
  rfl

theorem split_test (q : ℝ × ℝ) (l : ℝ) (t a b : ℂ) (x y v : C2) :
    moment x y (column ((l:ℂ)*t) q.1 a v) (column ((l:ℂ)*t) q.2 b v) =
      l * (⟪combination q x y,t • vacuum⟫_ℂ).im + (⟪randomRow a b x y,v⟫_ℂ).im := by
  have he : ⟪x,column ((l:ℂ)*t) q.2 b v⟫_ℂ - ⟪y,column ((l:ℂ)*t) q.1 a v⟫_ℂ =
      (l:ℂ) * ⟪combination q x y,t • vacuum⟫_ℂ + ⟪randomRow a b x y,v⟫_ℂ := by
    simp only [column,combination,randomRow,inner_add_right,inner_sub_left,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  rw [moment,he,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem descend {f : Stage → ℝ} (h : Tendsto (fun z => f (earlyIndex z)) both (𝓝 0)) :
    Tendsto f high (𝓝 0) := by
  intro s hs
  have hh : ∀ᶠ z in both, f (earlyIndex z) ∈ s := h hs
  apply iter_eventually.mpr
  filter_upwards [iter_eventually.mp hh] with n hn
  obtain ⟨_,hk⟩ := (iter_eventually.mp hn).exists
  exact hk

variable {C : Construction} {B : Batch C} {i : Fin 3} {A : Axis}
  {q : ℝ × ℝ} {a b t : ℂ} {l : ℝ} {v : Stage → C2}

def common (B : Batch C) (i : Fin 3) (q : ℝ × ℝ) (t a b : ℂ) (z : Stage) :=
  randomRow a b ((sign B i q t z).act (first B i z)) ((sign B i q t z).act (second B i z))

theorem common_limit {K : ℝ} (hb : ∀ᶠ z in high, ‖v z‖ ≤ K)
    (hc : Tendsto (fun z => (⟪v (earlyIndex z),v (lateIndex z)⟫_ℂ).re) both (𝓝 0))
    (B : Batch C) (i : Fin 3) (q : ℝ × ℝ) (t a b : ℂ) :
    Tendsto (fun z => (⟪common B i q t a b (earlyIndex z),v (lateIndex z)⟫_ℂ).im)
      both (𝓝 0) := by
  intro s hs
  apply iter_eventually.mpr
  apply Eventually.of_forall
  intro n
  exact decorrelate (x := fun k => common B i q t a b (n,k)) hb
    (fun k => random_bound a b (sign_norm B i q t (n,k) (first_bound B i _))
      (sign_norm B i q t (n,k) (second_bound B i _))) hc hs

theorem coordinate (hB : B.Failing) (hl : 0 < l)
    (hab : a * Complex.I * star b - b * Complex.I * star a ≠ 0)
    (hp : ∀ z, ⟪vacuum,v z⟫_ℂ = 0)
    (hx : Near high (fun z => A.read C i z (B.x z))
      (fun z => column ((l:ℂ)*t) q.1 a (v z)))
    (hy : Near high (fun z => A.read C i z (B.y z))
      (fun z => column ((l:ℂ)*t) q.2 b (v z))) :
    Tendsto (fun z => coordTest (preRow B i q z) t) high (𝓝 0) := by
  have ha : a ≠ 0 := by
    intro he
    simp [he] at hab
  obtain ⟨K,hK⟩ := noise_bound hB ha hx
  have hc := correlations hB hab hp hx hy
  have ht := (tested hB t hx hy).sub (common_limit hK hc B i q t a b)
  rw [sub_zero] at ht
  apply descend
  have hr := ht.div_const l
  rw [zero_div] at hr
  apply hr.congr'
  refine Eventually.of_forall fun z => ?_
  dsimp only [common]
  rw [split_test,add_sub_cancel_right,mul_div_cancel_left₀ _ hl.ne',← act_combination]
  rfl

end GroupOne
end OperatorPhaseRetrieval.Three

end

/-! Section 6. Row factorizations in one setting imply concentration of
the corresponding real combination in that setting. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology GroupOne
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem concentration_of_rows {C : Construction} {B : Batch C} (hB : B.Failing)
    (i : Fin 3) (q : ℝ × ℝ) (_hq : q ≠ 0)
    (hd : ∃ d : Stage → C2, ∃ l : ℝ, 0 < l ∧
      (∀ z, d z ∈ C.M.positive true) ∧ Tendsto (fun z => ‖d z‖) high (𝓝 l) ∧
      Tendsto (fun z => ‖C.Q i true (B.x z) - (q.1:ℂ) • d z‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.Q i true (B.y z) - (q.2:ℂ) • d z‖) high (𝓝 0))
    (hw : ∃ (a b : ℂ) (w : Stage → C.M.data), a * Complex.I * star b - b * Complex.I * star a ≠ 0 ∧
      Tendsto (fun z => ‖C.M.u (i,true) (B.x z) - a • w z‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.M.u (i,true) (B.y z) - b • w z‖) high (𝓝 0))
    (hx : Tendsto (fun z => ‖C.N i true (B.x z)‖) high (𝓝 0))
    (hy : Tendsto (fun z => ‖C.N i true (B.y z)‖) high (𝓝 0)) :
    Tendsto (fun z => massOne (C.U i (combination q (B.f z) (B.g z)))) high (𝓝 0) := by
  obtain ⟨d,l,hl,hp,hn,h₁,h₂⟩ := hd
  obtain ⟨a,b,w,hab,hw₁,hw₂⟩ := hw
  have hc (t : ℂ) (ht : t = 1 ∨ t = Complex.I) :
      Tendsto (fun z => coordTest (preRow B i q z) t) high (𝓝 0) := by
    obtain ⟨A,hA⟩ := Axis.exists_phase C.M hp ht
    exact coordinate (A := A) (v := fun z => A.noise C i z (w z))
      (l := l/2) hB (half_pos hl) hab (fun z => A.mean_noise C i z (w z))
      (column_near (x := B.x) (r := q.1) (w := w) hA hn h₁ hx hw₁)
      (column_near (x := B.y) (r := q.2) (w := w) hA hn h₂ hy hw₂)
  apply massOne_limit _ (prefix_near B i q)
  refine squeeze_zero (fun _ => massOne_nonneg _) (fun _ => massOne_quadratures _) ?_
  simpa only [abs_zero,zero_add] using
    (hc 1 (.inl rfl)).abs.add (hc Complex.I (.inr rfl)).abs

end OperatorPhaseRetrieval.Three

end

/-! Simultaneous selection of small values in the three output spaces. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace

theorem spike_of_high {C : Construction} {B : Batch C}
    (hf : ∀ k, ‖(B.D k).f‖ = 1) (hg : ∀ k, ‖(B.D k).g‖ = 1)
    (ho : ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0)
    (p : Fin 3 → ℝ × ℝ) (hp : Pairwise fun i j => detRow (p i) (p j) ≠ 0)
    (h : ∀ i, Tendsto (fun z => massOne (C.U i (combination (p i) (B.f z) (B.g z))))
      high (𝓝 0)) : Spike C.U := by
  have he (n : ℕ) : ∃ z, ∀ i,
      massOne (C.U i (combination (p i) (B.f z) (B.g z))) < 1 / ((n:ℝ) + 1) := by
    have hu : ∀ᶠ z in high, ∀ i,
        massOne (C.U i (combination (p i) (B.f z) (B.g z))) < 1 / ((n:ℝ) + 1) :=
      eventually_all.mpr fun i => (h i).eventually (gt_mem_nhds (by positivity))
    exact hu.exists
  choose z hz using he
  refine spike_of_rows C.U p hp (fun n => B.f (z n)) (fun n => B.g (z n))
    (fun n => hf (z n).2) (fun n => hg (z n).2) (fun n => ho (z n).2) ?_
  intro i
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ) ≤ (n:ℝ)+1)
      tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => massOne_nonneg _) (fun n => (hz n i).le)
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)

end OperatorPhaseRetrieval.Three

end
