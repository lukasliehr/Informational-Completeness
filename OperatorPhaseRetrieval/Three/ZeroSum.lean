import Mathlib.Tactic.FinCases
import OperatorPhaseRetrieval.Three.Moments
import OperatorPhaseRetrieval.Three.Passive

/-! Detecting both real coordinates of a prefix by bounded real multipliers. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

def signTest (d z : ℂ) : ℝ := if 0 ≤ (star z * d).im then 1 else -1

theorem signTest_meas (d : ℂ) : Measurable (signTest d) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_le measurable_const (by fun_prop)

theorem signTest_abs (d z : ℂ) : |signTest d z| = 1 := by
  unfold signTest
  split <;> simp

theorem signTest_value (d z : ℂ) :
    (⟪(signTest d z:ℂ) * z,d⟫_ℂ).im = |(star z * d).im| := by
  have he : ⟪(signTest d z:ℂ) * z,d⟫_ℂ = (signTest d z:ℂ) * (star z * d) := by
    simp [RCLike.inner_apply]
    ring
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  unfold signTest
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  · next h => rw [neg_one_mul,abs_of_neg (not_le.mp h)]

namespace WhiteNoise
local notation "C2" => Lp ℂ 2 normalProduct

def quadrature (d : ℂ) (z : C2) : Test normalProduct where
  val ω := signTest d (z ω)
  level := 1
  level_nonneg := zero_le_one
  meas := (signTest_meas d).comp (Lp.stronglyMeasurable _).measurable
  bound := Filter.Eventually.of_forall (fun _ => (signTest_abs _ _).le)

theorem quadrature_based {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {W : WhiteNoise T} {A : Submodule ℝ T} {z : C2} (hz : W.Based A z) (d : ℂ) :
    W.Based A (fun ω => ((quadrature d z).val ω : ℂ)) := by
  obtain ⟨φ,hφ,he⟩ := hz
  refine ⟨fun y => (signTest d (φ y) : ℂ),((signTest_meas d).comp hφ).complex_ofReal,?_⟩
  filter_upwards [he] with ω h
  exact congrArg (fun t => (signTest d t : ℂ)) h

def coordTest (z : C2) (d : ℂ) :=
  (⟪(quadrature d z).act z,d • vacuum⟫_ℂ).im

theorem coordTest_eq (z : C2) (d : ℂ) :
    coordTest z d = ∫ ω, |(star (z ω) * d).im| ∂normalProduct := by
  rw [coordTest,MeasureTheory.L2.inner_def,← RCLike.im_to_complex,
    ← integral_im (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [(quadrature d z).act_ae z,Lp.coeFn_smul d vacuum,vacuum_ae] with ω hq hd hv
  rw [hq,hd,Pi.smul_apply,hv,smul_eq_mul,mul_one]
  exact signTest_value d (z ω)

theorem massOne_quadratures (z : C2) :
    massOne z ≤ |coordTest z 1| + |coordTest z Complex.I| := by
  refine le_trans ?_ (add_le_add (le_abs_self _) (le_abs_self _))
  rw [coordTest_eq,coordTest_eq]
  have hi := (Lp.memLp z).integrable (by norm_num)
  simp only [mul_one,Complex.star_def,Complex.conj_im,abs_neg,Complex.mul_im,Complex.conj_re,
    Complex.I_re,Complex.I_im,mul_zero,add_zero]
  have hr : Integrable (fun ω => |(z ω).re|) normalProduct := hi.re.abs
  have hm : Integrable (fun ω => |(z ω).im|) normalProduct := hi.im.abs
  rw [add_comm,← integral_add hr hm]
  exact integral_mono hi.norm (hr.fun_add hm) (fun ω => Complex.norm_le_abs_re_add_abs_im _)

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! A cyclic determinant converts three concentrations into one exact zero sum. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "C2" => Lp ℂ 2 normalProduct

def combination (p : ℝ × ℝ) (x y : E) := (p.2:ℂ) • x - (p.1:ℂ) • y

theorem combination_norm (p : ℝ × ℝ) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : (⟪x,y⟫_ℂ).re = 0) :
    ‖combination p x y‖ = Real.sqrt (p.1^2+p.2^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [combination,norm_sub_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,
    norm_smul,norm_smul,hx,hy,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  simp [ho,add_comm]

def minor (p : Fin 3 → ℝ × ℝ) (i : Fin 3) : ℝ :=
  detRow (p (i+1)) (p (i+2))

theorem combination_sum (p : Fin 3 → ℝ × ℝ) (x y : E) :
    ∑ i, (minor p i:ℂ) • combination (p i) x y = 0 := by
  rw [Fin.sum_univ_three]
  change (detRow (p 1) (p 2) : ℂ) • combination (p 0) x y +
    (detRow (p 2) (p 0) : ℂ) • combination (p 1) x y +
    (detRow (p 0) (p 1) : ℂ) • combination (p 2) x y = 0
  simp only [detRow,combination,Complex.ofReal_sub,Complex.ofReal_mul]
  module

theorem massOne_smul (c : ℂ) (z : C2) : massOne (c • z) = ‖c‖ * massOne z := by
  rw [massOne,massOne,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c z] with ω h
  rw [h,Pi.smul_apply,smul_eq_mul,norm_mul]

theorem massOne_triangle (z w : C2) : massOne z ≤ massOne w + ‖z-w‖ := by
  have hh := massOne_le (z-w)
  refine le_trans ?_ (add_le_add le_rfl hh)
  have hi (x : C2) := ((Lp.memLp x).integrable (by norm_num)).norm
  rw [massOne,massOne,massOne,← integral_add (hi w) (hi (z-w))]
  refine integral_mono_ae (hi z) ((hi w).fun_add (hi (z-w))) ?_
  filter_upwards [Lp.coeFn_sub z w] with ω he
  rw [he,Pi.sub_apply]
  linarith [norm_sub_norm_le (z ω) (w ω)]

theorem massOne_limit {ι : Type*} {l : Filter ι} {z w : ι → C2}
    (hw : Tendsto (fun n => massOne (w n)) l (𝓝 0))
    (he : Tendsto (fun n => ‖z n - w n‖) l (𝓝 0)) :
    Tendsto (fun n => massOne (z n)) l (𝓝 0) :=
  squeeze_zero (fun _ => massOne_nonneg _) (fun _ => massOne_triangle _ _)
    (by simpa using hw.add he)

def Spike (U : Fin 3 → E ≃ₗᵢ[ℂ] C2) : Prop :=
  ∃ (d : Fin 3 → ℕ → E) (c : Fin 3 → ℝ), (∀ n, ∑ i, d i n = 0) ∧
    (∀ i, 0 < c i) ∧ (∀ i n, ‖d i n‖ = c i) ∧
    ∀ i, Tendsto (fun n => massOne (U i (d i n))) atTop (𝓝 0)

theorem spike_of_rows (U : Fin 3 → E ≃ₗᵢ[ℂ] C2)
    (p : Fin 3 → ℝ × ℝ) (hp : Pairwise fun i j => detRow (p i) (p j) ≠ 0)
    (x y : ℕ → E) (hx : ∀ n, ‖x n‖ = 1) (hy : ∀ n, ‖y n‖ = 1)
    (ho : ∀ n, (⟪x n,y n⟫_ℂ).re = 0)
    (hs : ∀ i, Tendsto (fun n => massOne (U i (combination (p i) (x n) (y n))))
      atTop (𝓝 0)) : Spike U := by
  let d (i : Fin 3) (n : ℕ) := (minor p i:ℂ) • combination (p i) (x n) (y n)
  refine ⟨d,fun i => ‖(minor p i:ℂ)‖ * Real.sqrt ((p i).1^2+(p i).2^2),
    fun _ => combination_sum _ _ _,?_,?_,?_⟩
  · intro i
    have hm : minor p i ≠ 0 := hp (show i+1 ≠ i+2 by revert i; decide)
    have h : (p i).1^2+(p i).2^2 ≠ 0 := by
      intro he
      have ha : (p i).1 = 0 := by nlinarith [sq_nonneg (p i).2]
      have hb : (p i).2 = 0 := by nlinarith [sq_nonneg (p i).1]
      apply hp (show i ≠ i+1 from (by decide : ∀ k : Fin 3, k ≠ k+1) i)
      simp [detRow,ha,hb]
    exact mul_pos (norm_pos_iff.mpr (by exact_mod_cast hm))
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm))
  · intro i n
    unfold d
    rw [norm_smul,combination_norm _ _ _ (hx n) (hy n) (ho n)]
  · intro i
    simp only [d,map_smul,massOne_smul]
    simpa only [mul_zero] using (hs i).const_mul ‖(minor p i:ℂ)‖

end OperatorPhaseRetrieval.Three

end

/-! Cyclic bookkeeping for a triple of signals with zero sum. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Vanishes (x : ℕ → F) := Tendsto x atTop (𝓝 0)

theorem vanishes_norm {x : ℕ → F} : Vanishes x ↔ Tendsto (fun n => ‖x n‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero

theorem vanishes_of_bound {x : ℕ → F} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n, ‖x n‖ ≤ b n) : Vanishes x :=
  vanishes_norm.mpr (squeeze_zero (fun _ => norm_nonneg _) h hb)

theorem cyclic_sum (d : Fin 3 → ℕ → E) (hd : ∀ n, ∑ i, d i n = 0)
    (j : Fin 3) (n : ℕ) : d j n + (d (j+1) n + d (j+2) n) = 0 := by
  have hh := hd n
  rw [Fin.sum_univ_three] at hh
  fin_cases j
  · change d 0 n + (d 1 n + d 2 n) = _
    rw [← add_assoc,hh]
  · change d 1 n + (d 2 n + d 0 n) = _
    rw [← hh]
    abel
  · change d 2 n + (d 0 n + d 1 n) = _
    rw [add_comm,hh]

variable [NormedSpace ℂ E] [NormedSpace ℂ F]

theorem cyclic_mapped (d : Fin 3 → ℕ → E) (hd : ∀ n, ∑ i, d i n = 0)
    (j : Fin 3) (A : E →ₗ[ℂ] F) (n : ℕ) :
    A (d (j+1) n) + A (d (j+2) n) = - A (d j n) := by
  rw [← map_add, ← map_neg]
  exact congrArg A (eq_neg_of_add_eq_zero_right (cyclic_sum d hd j n))

theorem vanish_others (d : Fin 3 → ℕ → E) (hd : ∀ n, ∑ i, d i n = 0)
    (j : Fin 3) (A : E →ₗ[ℂ] F) (h : Vanishes (fun n => A (d j n))) :
    Vanishes (fun n => A (d (j+1) n) + A (d (j+2) n)) := by
  unfold Vanishes at *
  simp_rw [cyclic_mapped d hd j A]
  simpa only [neg_zero] using h.neg

theorem vanish_all (d : Fin 3 → ℕ → E) (hd : ∀ n, ∑ i, d i n = 0)
    (j : Fin 3) (A : E →ₗ[ℂ] F)
    (h₁ : Vanishes (fun n => A (d (j+1) n))) (h₂ : Vanishes (fun n => A (d (j+2) n))) :
    ∀ i, Vanishes (fun n => A (d i n)) := by
  have hall : ∀ a b : Fin 3, a = b ∨ a = b+1 ∨ a = b+2 := by decide
  intro i
  rcases hall i j with rfl|rfl|rfl
  · unfold Vanishes at *
    have hh := (h₁.add h₂).neg
    simp only [cyclic_mapped d hd,neg_neg,add_zero,neg_zero] at hh
    exact hh
  · exact h₁
  · exact h₂

end OperatorPhaseRetrieval.Three

end

/-! Sufficient identities for the obstruction to three simultaneous concentrations.
All hypotheses are pointwise on a single input. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {T E H : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "C2" => Lp ℂ 2 normalProduct

def PassiveView.blockPart (V : PassiveView T E H) (f : C2) :=
  (V.W.block V.A V.D).starProjection (V.I.coeff f)

theorem PassiveView.observed_of_error (V : PassiveView T E H)
    (U : H ≃ₗᵢ[ℂ] C2) (d : ℕ → H) {k : ℝ} (hk : 0 < k) (hd : ∀ n, ‖d n‖ = k)
    (h₁ : Tendsto (fun n => massOne (U (d n))) atTop (𝓝 0)) (w : ℕ → HT E H)
    (P : H →ₗ[ℂ] C2) (hp : Vanishes (fun n => P (d n)))
    (he : ∀ n, ‖pack V.P V.U (w n) - V.blockPart (U (d n))‖ ≤ ‖P (d n)‖) :
    V.Observed atTop w := by
  refine ⟨fun n => U (d n), fun n => V.blockPart (U (d n)), k,hk.le,
    fun n => by rw [U.norm_map,hd],h₁,?_,?_,?_⟩
  · intro n
    exact ((V.W.block V.A V.D).orthogonalProjectionOnto _).property
  · exact fun _ => Submodule.sub_starProjection_mem_orthogonal _
  · exact squeeze_zero (fun _ => norm_nonneg _) he (vanishes_norm.mp hp)

def lowSize (W : WhiteNoise T) (f : C2) :=
  ‖⟪WhiteNoise.vacuum,f⟫_ℂ‖ + ‖W.linearSpace.starProjection f‖

/-- Private coordinate p includes the scalar, F, L and Y. On one double
summand x,y are the two input columns and V,V' the other settings. -/
structure Readout (T E : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Fin 3 → H ≃ₗᵢ[ℂ] C2) where
  W : WhiteNoise T
  p : Fin 3 → H →ₗ[ℂ] C2
  x : Fin 3 → Bool → H →ₗ[ℂ] HT E H
  y : Fin 3 → Bool → H →ₗ[ℂ] HT E H
  V : Fin 3 → Bool → PassiveView T E H
  V' : Fin 3 → Bool → PassiveView T E H
  total : ∀ d, ‖d‖ ≤ ∑ j, (‖p j d‖ + ∑ r, (‖x j r d‖ + ‖y j r d‖))
  priv : ∀ j i, j ≠ i → ∀ d, ‖p j d‖ ≤ lowSize W (U i d)
  own : ∀ j r d, ‖y j r d‖ ≤ lowSize W (U j d)
  mate : ∀ j r d, ‖pairedMate (alpha r) beta (x j r d) (y j r d)‖ ≤ lowSize W (U (j+1) d)
  mate' : ∀ j r d, ‖pairedMate (star (alpha r)) (-beta) (x j r d) (y j r d)‖ ≤
    lowSize W (U (j+2) d)
  frame : ∀ j r d, (1/5:ℝ) * ‖d‖^2 ≤
    ‖(V j r).earlier d‖^2 + ‖(V' j r).earlier d‖^2
  passive : ∀ j r d, let K := V j r;
    ‖pack K.P K.U (pairedRow (alpha r) beta (x j r d) (y j r d)) -
      K.blockPart (U (j+1) d)‖ ≤ ‖p (j+1) d‖
  passive' : ∀ j r d, let K := V' j r;
    ‖pack K.P K.U (pairedRow (star (alpha r)) (-beta) (x j r d) (y j r d)) -
      K.blockPart (U (j+2) d)‖ ≤ ‖p (j+2) d‖

end OperatorPhaseRetrieval.Three

end

/-! No three zero-sum unit-scale inputs can simultaneously concentrate
under measurements with the specified low-order and passive readouts. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Readout
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {T E H : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : Fin 3 → H ≃ₗᵢ[ℂ] L2 normalProduct} (R : Readout T E U)

include R in
theorem no_spike : ¬ Spike U := by
  rintro ⟨d,k,hd,hk,hn,h₁⟩
  have small (i : Fin 3) : Tendsto (fun n => lowSize R.W (U i (d i n))) atTop (𝓝 0) := by
    obtain ⟨h₀,h₂,_⟩ := R.W.vanishing_projections ⊥ (f := fun n => U i (d i n))
      (hk i).le (fun n => by rw [LinearIsometryEquiv.norm_map,hn]) (h₁ i)
    simpa only [zero_add,lowSize] using h₀.add h₂
  have priv (j i : Fin 3) : Vanishes (fun n => R.p j (d i n)) := by
    apply vanish_all d hd j (R.p j) _ _ i
    · have h : j ≠ j+1 := (by decide : ∀ a : Fin 3, a ≠ a+1) j
      exact vanishes_of_bound (small _) (fun n => R.priv _ _ h _)
    · have h : j ≠ j+2 := (by decide : ∀ a : Fin 3, a ≠ a+2) j
      exact vanishes_of_bound (small _) (fun n => R.priv _ _ h _)
  have both (j : Fin 3) (r : Bool) :
      (∀ i, Vanishes (fun n => R.x j r (d i n))) ∧
      (∀ i, Vanishes (fun n => R.y j r (d i n))) := by
    let x := R.x j r
    let y := R.y j r
    let a := fun n => pairedRow (alpha r) beta (x (d (j+1) n)) (y (d (j+1) n))
    let b := fun n => pairedRow (star (alpha r)) (-beta) (x (d (j+2) n)) (y (d (j+2) n))
    have ha := (R.V j r).observed_of_error (U (j+1)) (d (j+1)) (hk _) (hn _) (h₁ _)
      a (R.p (j+1)) (priv _ _) (fun n => R.passive j r _)
    have hb := (R.V' j r).observed_of_error (U (j+2)) (d (j+2)) (hk _) (hn _) (h₁ _)
      b (R.p (j+2)) (priv _ _) (fun n => R.passive' j r _)
    have hy : Vanishes (fun n => y (d j n)) :=
      vanishes_of_bound (small j) (fun n => R.own j r _)
    have hp := double_recovery (R.V j r) (R.V' j r)
      (by norm_num : (0:ℝ) < 1/5) (R.frame j r) r
      (u := fun n => x (d (j+1) n)) (v := fun n => y (d (j+1) n))
      (x := fun n => x (d (j+2) n)) (y := fun n => y (d (j+2) n))
      (vanish_others d hd j y hy)
      (vanishes_of_bound (small (j+1)) (fun n => R.mate j r _))
      (vanishes_of_bound (small (j+2)) (fun n => R.mate' j r _)) ha hb
    exact ⟨vanish_all d hd j x hp.1.1 hp.2.1,vanish_all d hd j y hp.1.2 hp.2.2⟩
  have htotal (i : Fin 3) : Tendsto (fun n => ∑ j, (‖R.p j (d i n)‖ +
      ∑ r, (‖R.x j r (d i n)‖ + ‖R.y j r (d i n)‖))) atTop (𝓝 0) := by
    have hpair (j : Fin 3) (r : Bool) :
        Tendsto (fun n => ‖R.x j r (d i n)‖ + ‖R.y j r (d i n)‖) atTop (𝓝 0) := by
      simpa only [zero_add] using (vanishes_norm.mp ((both j r).1 i)).add
        (vanishes_norm.mp ((both j r).2 i))
    have hj (j : Fin 3) : Tendsto (fun n => ‖R.p j (d i n)‖ +
        ∑ r, (‖R.x j r (d i n)‖ + ‖R.y j r (d i n)‖)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero,add_zero] using (vanishes_norm.mp (priv j i)).add
        (tendsto_finsetSum Finset.univ (fun r _ => hpair j r))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hj j)
  exact (hk 0).not_ge (ge_of_tendsto (htotal 0)
    (Eventually.of_forall fun n => (hn 0 n).symm.trans_le (R.total _)))

end OperatorPhaseRetrieval.Three.Readout

end
