import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import OperatorPhaseRetrieval.Three.Clipping

/-! Finite Hilbert space estimates for clipping and the group-one tests. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Finset
open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sum_norm_sq (s : Finset ι) (v : ι → E)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℝ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply sum_congr rfl
  intro i hi
  rw [inner_sum, sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
  exact fun j hj hji => ho i hi j hj (Ne.symm hji)

/-- No estimate on the diagonal other than the norm bound is needed. -/
theorem sum_sq_of_cross (s : Finset ι) (v : ι → E) {b ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ i ∈ s, ‖v i‖^2 ≤ b)
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℝ ≤ ε) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * b + (s.card : ℝ)^2 * ε := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ ≤ ∑ _i ∈ s, (b + (s.card : ℝ) * ε) := by
      apply sum_le_sum
      intro i hi
      rw [inner_sum]
      have h (j) (hj : j ∈ s) : ⟪v i,v j⟫_ℝ ≤ (if i = j then b else 0) + ε := by
        by_cases hij : i = j
        · subst j
          rw [if_pos rfl, real_inner_self_eq_norm_sq]
          exact (hd i hi).trans (le_add_of_nonneg_right he)
        · rw [if_neg hij, zero_add]
          exact hx i hi j hj hij
      refine (sum_le_sum h).trans ?_
      rw [sum_add_distrib, sum_ite_eq, if_pos hi, sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem average_bound (s : Finset ι) (hs : 0 < s.card) (v : ι → E)
    {b ε : ℝ} (he : 0 ≤ ε) (hd : ∀ i ∈ s, ‖v i‖^2 ≤ b)
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℝ ≤ ε) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, v i‖ ^ 2 ≤ b / (s.card : ℝ) + ε := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ ≤ ((s.card : ℝ)⁻¹)^2 * ((s.card : ℝ) * b + (s.card : ℝ)^2 * ε) :=
      mul_le_mul_of_nonneg_left (sum_sq_of_cross s v he hd hx) (sq_nonneg _)
    _ = _ := by field_simp

end OperatorPhaseRetrieval.Three

end

/-! Averaging tests against a common prefix. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace
open Finset

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mean_test (s : Finset ι) (hs : 0 < s.card) (v : ι → E) (x : E)
    {b δ ε : ℝ} (hd : 0 ≤ δ)
    (hb : ∀ i ∈ s, ‖v i‖^2 ≤ b)
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (⟪v i,v j⟫_ℂ).re ≤ δ)
    (a : ι → ℝ) {c t : ℝ} (ha : ∀ i ∈ s, c ≤ a i)
    (h : ∀ i ∈ s, |a i * t + (⟪x,v i⟫_ℂ).im| ≤ ε) :
    c * |t| ≤ ε + ‖x‖ * Real.sqrt (b / (s.card:ℝ) + δ) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let y := (s.card:ℝ)⁻¹ • ∑ i ∈ s, v i
  have hn : ‖y‖ ≤ Real.sqrt (b / (s.card:ℝ) + δ) := by
    apply Real.le_sqrt_of_sq_le
    exact average_bound s hs v hd hb hx
  have hv := (Complex.abs_im_le_norm ⟪x,y⟫_ℂ).trans
    ((norm_inner_le_norm (𝕜 := ℂ) x y).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have he : |(∑ i ∈ s, a i)*t + (⟪x,∑ i ∈ s, v i⟫_ℂ).im| ≤ (s.card:ℝ) * ε := by
    rw [inner_sum,Complex.im_sum,sum_mul,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  have hw : (s.card:ℝ) * c ≤ ∑ i ∈ s, a i := by
    simpa [nsmul_eq_mul] using sum_le_sum ha
  have hy : (⟪x,y⟫_ℂ).im = (s.card:ℝ)⁻¹ * (⟪x,∑ i ∈ s, v i⟫_ℂ).im := by
    unfold y
    rw [← Complex.coe_smul,inner_smul_right,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
  rw [hy,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at hv
  have hk := abs_sub ((∑ i ∈ s, a i)*t + (⟪x,∑ i ∈ s, v i⟫_ℂ).im)
    (⟪x,∑ i ∈ s, v i⟫_ℂ).im
  rw [add_sub_cancel_right,abs_mul] at hk
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith [mul_le_mul_of_nonneg_right (hw.trans (le_abs_self _)) (abs_nonneg t)]

end OperatorPhaseRetrieval.Three

end

/-! A genuinely complex row detects real correlations of the centered terms. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def moment (a b u v : E) := (⟪a,v⟫_ℂ - ⟪b,u⟫_ℂ).im

def phaseCoefficient (p q : ℂ) : ℝ := (star p * q - star q * p).im

theorem phaseCoefficient_ne {p q : ℂ}
    (h : p * Complex.I * star q - q * Complex.I * star p ≠ 0) : phaseCoefficient p q ≠ 0 := by
  intro he
  have hh : star p * q - star q * p = 0 := by
    apply Complex.ext
    · simp [Complex.mul_re]; ring
    · exact he
  apply h
  linear_combination -Complex.I * hh

theorem factor_moment (e x y : E) (he : ⟪e,x⟫_ℂ = 0) (hf : ⟪e,y⟫_ℂ = 0)
    (a b p q : ℂ) (r s : ℝ) :
    moment ((a*r) • e + p • x) ((a*s) • e + q • x)
      ((b*r) • e + p • y) ((b*s) • e + q • y) =
      phaseCoefficient p q * (⟪x,y⟫_ℂ).re := by
  have hx : ⟪x,e⟫_ℂ = 0 := inner_eq_zero_symm.mp he
  have hh : ⟪(a*r) • e + p • x,(b*s) • e + q • y⟫_ℂ -
      ⟪(a*s) • e + q • x,(b*r) • e + p • y⟫_ℂ =
      (star p * q - star q * p) * ⟪x,y⟫_ℂ := by
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,hx,hf,
      Complex.star_def,map_mul,Complex.conj_ofReal]
    ring
  have h₀ : (star p * q - star q * p).re = 0 := by
    simp [Complex.mul_re]; ring
  rw [moment,hh,Complex.mul_im,h₀,zero_mul,zero_add,phaseCoefficient]

end OperatorPhaseRetrieval.Three

end

/-! A geometric off-diagonal estimate. No adapted summation by parts is needed. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Finset
open scoped InnerProductSpace

def triangleWeight (q : ℝ) (i j : ℕ) := if i ≤ j then q^(j-i) else 0

theorem triangle_sum {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, triangleWeight q i j ≤ (1-q)⁻¹ := by
  classical
  unfold triangleWeight
  rw [← sum_filter]
  let t := s.filter (i ≤ ·)
  have hi : Set.InjOn (fun j => j-i) (↑t : Set ℕ) := by
    intro x hx y hy he
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    dsimp at he
    omega
  have hh := hasSum_geometric_of_lt_one hq hl
  have hb := hh.summable.sum_le_tsum (t.image (fun j => j-i)) (fun _ _ => pow_nonneg hq _)
  rw [sum_image hi,hh.tsum_eq] at hb
  exact hb

theorem norm_sq_geometric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ℕ) (v : ℕ → E) (r : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ‖⟪v i,v j⟫_ℂ‖ ≤ q^(j-i) * r i) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ 2 * (1-q)⁻¹ * ∑ i ∈ s, r i := by
  let a := fun i j => triangleWeight q i j * r i
  have ha (i : ℕ) (hi : i ∈ s) (j : ℕ) : 0 ≤ a i j := by
    apply mul_nonneg _ (hr i hi)
    unfold triangleWeight
    split <;> positivity
  have hc (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      ‖⟪v i,v j⟫_ℂ‖ ≤ a i j + a j i := by
    rcases le_total i j with ht|ht
    · refine (h i hi j hj ht).trans (le_add_of_le_of_nonneg ?_ (ha j hj i))
      simp [a,triangleWeight,ht]
    · rw [← inner_conj_symm, RCLike.norm_conj]
      refine (h j hj i hi ht).trans (le_add_of_nonneg_of_le (ha i hi j) ?_)
      simp [a,triangleWeight,ht]
  have hb : ∑ i ∈ s, ∑ j ∈ s, a i j ≤ (1-q)⁻¹ * ∑ i ∈ s, r i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    unfold a
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (triangle_sum hq hl s i) (hr i hi)
  have hn := norm_sum_le s (fun i => ∑ j ∈ s, ⟪v i,v j⟫_ℂ)
  simp only [← inner_sum,← sum_inner,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hn
  simp only [inner_sum] at hn
  refine hn.trans ((sum_le_sum (fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum (fun j hj => hc i hi j hj)))).trans ?_)
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i)]
  linarith

end OperatorPhaseRetrieval.Three

end

/-! The sum of clipped earlier multipliers against later increments.
Pair the two tails first, so that only the later tail enters both factors. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A B : Submodule ℝ T}
local notation "C2" => Lp ℂ 2 normalProduct

def tail (W : WhiteNoise T) (A : Submodule ℝ T) (z : C2) := z - W.pastPart A z

theorem act_tail {m : Test normalProduct} (hm : W.Based A (fun ω => (m.val ω : ℂ)))
    (z : C2) : m.act (W.tail A z) ∈ (W.past A)ᗮ := by
  intro y hy
  rw [← m.symmetric]
  have h := (W.mem_past A _).mpr (W.based_act ((W.mem_past _ _).mp hy) m hm)
  exact (W.past A).inner_right_of_mem_orthogonal h (Submodule.sub_starProjection_mem_orthogonal z)

theorem tail_inner {m n : Test normalProduct}
    (hm : W.Based A (fun ω => (m.val ω : ℂ))) (hn : W.Based B (fun ω => (n.val ω : ℂ)))
    (h : A ≤ B) (z : C2) :
    ⟪m.act (W.tail A z),n.act (W.tail B z)⟫_ℂ =
      ⟪m.act (W.tail B z),n.act (W.tail B z)⟫_ℂ := by
  have hb : W.Based B (W.tail A z - W.tail B z : C2) := by
    rw [tail,tail,sub_sub_sub_cancel_left]
    exact (W.prefix_based B z).sub ((W.prefix_based A z).mono h)
  have he := (W.past B).inner_right_of_mem_orthogonal
    ((W.mem_past B _).mpr (W.based_act hb m (hm.mono h))) (act_tail hn z)
  rwa [m.act_sub,inner_sub_left,sub_eq_zero] at he

theorem tail_sum (s : Finset ℕ) (D : ℕ → Submodule ℝ T) (hm : Monotone D)
    (m : ℕ → Test normalProduct)
    (hb : ∀ i ∈ s, W.Based (D i) (fun ω => ((m i).val ω : ℂ)))
    (c : ℕ → ℂ) (z : C2) (σ r : ℕ → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hr' : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → r j ≤ r i)
    (hσ : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ‖W.tail (D j) z‖ ≤ q^(j-i) * σ i)
    (hc : ∀ i ∈ s, ‖c i‖ * (m i).level * σ i ≤ r i) :
    ‖∑ i ∈ s, c i • (m i).act (W.tail (D i) z)‖^2 ≤
      2 * (1-q)⁻¹ * ∑ i ∈ s, (r i)^2 := by
  refine norm_sq_geometric s _ _ hq hl (fun i _ => sq_nonneg _) ?_
  intro i hi j hj hij
  have h (k : ℕ) (hk : k ∈ s) (hkj : k ≤ j) :
      ‖c k‖ * ‖(m k).act (W.tail (D j) z)‖ ≤ q^(j-k) * r k := by
    calc
      _ ≤ ‖c k‖ * ((m k).level * (q^(j-k) * σ k)) :=
        mul_le_mul_of_nonneg_left (((m k).act_bound _).trans
          (mul_le_mul_of_nonneg_left (hσ k hk j hj hkj) (m k).level_nonneg)) (norm_nonneg _)
      _ = q^(j-k) * (‖c k‖ * (m k).level * σ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc k hk) (pow_nonneg hq _)
  have h₁ := h i hi hij
  have h₂ := h j hj le_rfl
  rw [Nat.sub_self,pow_zero,one_mul] at h₂
  rw [inner_smul_left,inner_smul_right,tail_inner (hb i hi) (hb j hj) (hm hij),
    norm_mul,norm_mul,RCLike.norm_conj]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  have hh := mul_le_mul h₁ (h₂.trans (hr' i hi j hj hij)) (by positivity)
    (mul_nonneg (pow_nonneg hq _) (hr i hi))
  linarith

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! A sequence of disjoint ordered intervals gives orthogonal centered errors. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem difference_sum (s : Finset ℕ) (D : ℕ → Submodule ℝ T) (hm : Monotone D)
    (v : ℕ → C2) (hv : ∀ i ∈ s, v i ∈ W.past (D (i+1))) (c : ℕ → ℂ) :
    ‖∑ i ∈ s, c i • W.tail (D i) (v i)‖^2 ≤ ∑ i ∈ s, ‖c i‖^2 * ‖v i‖^2 := by
  let u := fun i => c i • W.tail (D i) (v i)
  have ho {i j : ℕ} (hi : i ∈ s) (hij : i < j) : ⟪u i,u j⟫_ℂ = 0 := by
    have hu : W.tail (D i) (v i) ∈ W.past (D j) :=
      (W.past (D j)).sub_mem (W.past_mono (hm hij) (hv i hi))
        ((W.mem_past _ _).mpr ((W.prefix_based _ _).mono (hm hij.le)))
    have hh := (W.past (D j)).inner_right_of_mem_orthogonal hu
      (Submodule.sub_starProjection_mem_orthogonal (v j))
    dsimp [u,tail,pastPart] at *
    rw [inner_smul_left,inner_smul_right,hh,mul_zero,mul_zero]
  let : InnerProductSpace ℝ C2 := InnerProductSpace.complexToReal
  have hh (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (h : i ≠ j) :
      @inner ℝ C2 (Inner.rclikeToReal ℂ C2) (u i) (u j) = 0 := by
    change (⟪u i,u j⟫_ℂ).re = 0
    rcases lt_or_gt_of_ne h with h'|h'
    · rw [ho hi h',Complex.zero_re]
    · rw [inner_eq_zero_symm.mp (ho hj h'),Complex.zero_re]
  refine (sum_norm_sq s u hh).trans_le ?_
  apply Finset.sum_le_sum
  intro i _
  rw [show u i = c i • W.tail (D i) (v i) from rfl,norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (W.past_error _ _) _)
    (sq_nonneg _)

theorem increment_past {a b : ℝ} (hab : a ≤ b) (z : C2) :
    W.increment A a b z ∈ W.past (A.cut b) :=
  (W.mem_past _ _).mpr ((W.prefix_based _ _).sub
    ((W.prefix_based _ _).mono (A.mono hab)))

structure Intervals (A : CutFamily T) where
  a : ℕ → ℝ
  mono : Monotone a
  x : ℕ → T
  unit : ∀ i, ‖x i‖ = 1
  lo : ∀ i, x i ∈ (A.cut (a i))ᗮ
  hi : ∀ i, x i ∈ A.cut (a (i+1))
  t : ℕ → ℝ
  ht : ∀ i, 1 ≤ t i

namespace Intervals
variable (B : Intervals A)
def D (i : ℕ) := A.cut (B.a i)
theorem monoD : Monotone B.D := A.mono.comp B.mono
def gap (W : WhiteNoise T) (z : C2) (i : ℕ) := W.increment A (B.a i) (B.a (i+1)) z
def word (W : WhiteNoise T) (z : C2) (i : ℕ) : W.LastWord A :=
  ⟨B.a i,B.x i,W.pastPart (B.D i) z,B.lo i,W.prefix_based _ _⟩
theorem level (i : ℕ) : 0 ≤ 4*B.t i := by linarith [B.ht i]
def m (W : WhiteNoise T) (i : ℕ) := W.clipped (B.x i) (4*B.t i) (B.level i)
def err (I : W.Realization A) (z : C2) (i : ℕ) :=
  I.discrepancy (B.x i) (4*B.t i) (B.level i) (B.gap W z i)

theorem err_past (I : W.Realization A) (z : C2) (i : ℕ) :
    B.err I z i ∈ W.past (B.D (i+1)) :=
  I.discrepancy_past (B.hi i) (increment_past (B.mono (Nat.le_succ i)) z) _

theorem err_sum (I : W.Realization A) (z : C2) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ i ∈ s, c i • W.tail (B.D i) (B.err I z i)‖^2 ≤
      ∑ i ∈ s, (‖c i‖ * ((4*B.t i+1) * ‖B.gap W z i‖))^2 := by
  refine (difference_sum s B.D B.monoD (B.err I z) (fun i _ => B.err_past I z i) c).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (I.discrepancy_bound (B.unit i) _ _) _) (sq_nonneg _)

end Intervals
end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! The finite weighted clipping estimate, parameterized by the time cuts,
levels, weights and geometric tail bounds. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise.Intervals
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct
variable (B : Intervals A) (I : W.Realization A)

def remainder (z : C2) (i : ℕ) :=
  (B.m W i).act z - W.value A (B.word W z i) -
    contract (W.letter (B.x i)) (I.coeff (B.gap W z i))

def small (z : C2) (i : ℕ) :=
  ((B.m W i).act (W.pastPart (B.D i) z) - W.value A (B.word W z i)) +
    W.pastPart (B.D i) (B.err I z i)

theorem split (z : C2) (i : ℕ) :
    B.remainder I z i = B.small I z i + W.tail (B.D i) (B.err I z i) +
      (B.m W i).act (W.tail (B.D (i+1)) z) := by
  let m := B.m W i
  have he : B.err I z i =
      m.act (W.pastPart (B.D (i+1)) z) - m.act (W.pastPart (B.D i) z) -
        contract (W.letter (B.x i)) (I.coeff (B.gap W z i)) := by
    rw [← m.act_sub]
    rfl
  unfold remainder small tail
  rw [he,Test.act_sub]
  dsimp only [m]
  abel

theorem small_bound (z : C2) (i : ℕ) :
    ‖B.small I z i‖ ≤ 6 * Real.exp (-(2*(B.t i)^2)) * (‖z‖ + ‖B.gap W z i‖) := by
  unfold small
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (I.discrepancy_mean (B.lo i) (B.unit i) (B.ht i) (B.level i) _))
  rw [norm_sub_rev]
  exact (clip_product_bound (B.word W z i) (B.unit i) (B.ht i) (B.level i)).trans
    (mul_le_mul_of_nonneg_left (W.past_norm _ _) (by positivity))

theorem weighted (z : C2) (s : Finset ℕ) (c : ℕ → ℂ) (σ r : ℕ → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hr' : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → r j ≤ r i)
    (hσ : ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
      ‖W.tail (B.D (j+1)) z‖ ≤ q^(j-i) * σ i)
    (hc : ∀ i ∈ s, ‖c i‖ * (4*B.t i) * σ i ≤ r i) :
    ‖∑ i ∈ s, c i • B.remainder I z i‖ ≤
      (∑ i ∈ s, ‖c i‖ * (6 * Real.exp (-(2*(B.t i)^2)) * (‖z‖ + ‖B.gap W z i‖))) +
      Real.sqrt (∑ i ∈ s, (‖c i‖ * ((4*B.t i+1) * ‖B.gap W z i‖))^2) +
      Real.sqrt (2 * (1-q)⁻¹ * ∑ i ∈ s, (r i)^2) := by
  simp only [B.split I,smul_add,Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (Real.le_sqrt_of_sq_le (B.err_sum I z s c)))) ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (B.small_bound I z i) (norm_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    exact tail_sum s (fun i => B.D (i+1)) (fun _ _ h => B.monoD (Nat.add_le_add_right h 1))
      (B.m W) (fun i _ => (W.small_based (B.hi i) _ (B.level i)).congr (W.small_ae _ _ _))
      c z σ r hq hl hr hr' hσ hc

end OperatorPhaseRetrieval.Three.WhiteNoise.Intervals

end

/-! Harmonic weights on geometrically shrinking intervals. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

def harm (s : Finset ℕ) := ∑ i ∈ s, (1:ℝ) / i

theorem clip_decay {q : ℝ} (hq : 1/2 ≤ q) (i : ℕ) :
    Real.exp (-(2*(i:ℝ))) ≤ (1/2:ℝ)^i * q^i := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₂ : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith
  have h₃ : Real.exp (-2) ≤ (1/2)*q := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  rw [← neg_mul,mul_comm,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₃ _

theorem clip_harmonic_small (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i)
    {q d : ℝ} (hq : 1/2 ≤ q) (hd : 0 < d) (c : ℕ → ℂ) (u : ℕ → ℝ)
    (hu : ∀ i ∈ s, u i ≤ 2)
    (hc : ∀ i ∈ s, ‖c i‖ * (d*q^i) = 1 / (i:ℝ)) :
    ∑ i ∈ s, ‖c i‖ * (6 * Real.exp (-(2*(i:ℝ))) * u i) ≤ 24/d := by
  have he (i : ℕ) (hi : i ∈ s) :
      ‖c i‖ * (6 * Real.exp (-(2*(i:ℝ))) * u i) ≤ (12/d) * (1/2:ℝ)^i := by
    have hn : (1:ℝ) ≤ i := by exact_mod_cast hs i hi
    have hh := (hc i hi).trans_le ((div_le_iff₀ (by linarith : 0 < (i:ℝ))).mpr
      (show 1 ≤ 1 * (i:ℝ) by linarith))
    calc
      _ ≤ ‖c i‖ * (6 * ((1/2:ℝ)^i * q^i) * 2) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply (mul_le_mul_of_nonneg_left (hu i hi) (by positivity)).trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (clip_decay hq i) (by norm_num)) (by norm_num)
      _ = ((12/d) * (1/2:ℝ)^i) * (‖c i‖ * (d*q^i)) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hh
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.mul_sum]
  have hg := summable_geometric_two.sum_le_tsum s (fun _ _ => by positivity)
  rw [tsum_geometric_two] at hg
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 12/d)).trans_eq (by ring)

theorem harm_squares (s : Finset ℕ) (b : ℝ) :
    ∑ i ∈ s, (b / Real.sqrt i)^2 = b^2 * harm s := by
  unfold harm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_one_div]

theorem harm_interval {b n σ u : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hu : u ≤ σ) (hc : b * σ = 1/n) :
    b * ((4*Real.sqrt n + 1) * u) ≤ 5 / Real.sqrt n := by
  have ht : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn
  calc
    _ ≤ b * ((4*Real.sqrt n + 1) * σ) := by gcongr
    _ = (4*Real.sqrt n+1) * (b*σ) := by ring
    _ ≤ (5*Real.sqrt n) * (1/n) := by rw [hc]; gcongr; linarith
    _ = _ := by
      have hh := Real.sq_sqrt (by linarith : 0 ≤ n)
      field_simp
      linarith

namespace WhiteNoise.Intervals

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}

theorem harmonic_weighted (B : Intervals A) (I : W.Realization A) (z : L2 normalProduct)
    (hz : ‖z‖ ≤ 1) (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) (c : ℕ → ℂ)
    {q d : ℝ} (hq : 1/2 ≤ q) (hl : q ≤ 3/4) (hd : 0 < d)
    (ht : ∀ i ∈ s, B.t i = Real.sqrt i)
    (hgap : ∀ i ∈ s, ‖B.gap W z i‖ ≤ d*q^i)
    (hgap' : ∀ i ∈ s, ‖B.gap W z i‖ ≤ 1)
    (htail : ∀ i ∈ s, ‖W.tail (B.D (i+1)) z‖ ≤ d*q^i)
    (hc : ∀ i ∈ s, ‖c i‖ * (d*q^i) = 1 / (i:ℝ)) :
    ‖∑ i ∈ s, c i • B.remainder I z i‖ ≤ 24/d + 20*Real.sqrt (harm s) := by
  let r (i : ℕ) := 5 / Real.sqrt i
  have hn (i : ℕ) (hi : i ∈ s) : (1:ℝ) ≤ i := by exact_mod_cast hs i hi
  have hq' : 0 ≤ q := by linarith
  have hr (i : ℕ) (hi : i ∈ s) (j : ℕ) (_ : j ∈ s) (hij : i ≤ j) : r j ≤ r i := by
    have : 0 < (i:ℝ) := by linarith [hn i hi]
    unfold r; gcongr
  have hw (i : ℕ) (hi : i ∈ s) :
      ‖c i‖ * (4*B.t i) * (d*q^i) ≤ r i := by
    rw [ht i hi,mul_right_comm,hc i hi]
    refine le_trans ?_ (harm_interval (hn i hi) (norm_nonneg (c i)) le_rfl (hc i hi))
    rw [← hc i hi]
    have : 0 ≤ d*q^i := by positivity
    nlinarith only [mul_nonneg (norm_nonneg (c i)) this]
  have hσ (i : ℕ) (_ : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i ≤ j) :
      ‖W.tail (B.D (j+1)) z‖ ≤ q^(j-i) * (d*q^i) := by
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hij]
    exact htail j hj
  refine (B.weighted I z s c (fun i => d*q^i) r hq' (by linarith)
    (fun i _ => by unfold r; positivity) hr hσ hw).trans ?_
  have hH : 0 ≤ harm s := Finset.sum_nonneg fun _ _ => by positivity
  have h₁ := clip_harmonic_small s hs hq hd c (fun i => ‖z‖ + ‖B.gap W z i‖)
    (fun i hi => by linarith [hgap' i hi]) hc
  have h₂ : (∑ i ∈ s, (‖c i‖ * ((4*B.t i+1) * ‖B.gap W z i‖))^2) ≤ 5^2 * harm s := by
    rw [← harm_squares]
    apply Finset.sum_le_sum
    intro i hi
    rw [ht i hi]
    exact pow_le_pow_left₀ (by positivity)
      (harm_interval (hn i hi) (norm_nonneg _) (hgap i hi) (hc i hi)) _
  have h₃ : (1-q)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  have he : (∑ i ∈ s, ‖c i‖ * (6 * Real.exp (-(2*(B.t i)^2)) * (‖z‖ + ‖B.gap W z i‖))) ≤
      24/d := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h₁
    intro i hi
    rw [ht i hi,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (∑ i ∈ s, (r i)^2) = 5^2 * harm s from harm_squares s 5]
  rw [show 24/d + 20 * Real.sqrt (harm s) = 24/d + 5 * Real.sqrt (harm s) +
    15 * Real.sqrt (harm s) by ring]
  refine add_le_add (add_le_add he ?_) ?_
  · apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hH]
    exact ⟨by positivity,h₂⟩
  · apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hH]
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right h₃ hH]⟩

end WhiteNoise.Intervals
end OperatorPhaseRetrieval.Three

end

/-! The finite cancellation estimate. The three scalar tests can be in
different spaces, so this applies before and after the passive packing. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace
open Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def weightedVector (s : Finset ℕ) (b : ℕ → ℝ) (x : ℕ → E) := ∑ i ∈ s, (b i:ℂ) • x i

theorem weighted_moment (s : Finset ℕ) (b : ℕ → ℝ) (x y : ℕ → E) (u v : E) :
    ∑ i ∈ s, b i * moment (x i) (y i) u v =
    moment (weightedVector s b x) (weightedVector s b y) u v := by
  simp only [moment,weightedVector,sum_inner,← sum_sub_distrib,Complex.im_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_smul_left,← mul_sub]
  simp

theorem weighted_bound (s : Finset ℕ) (b : ℕ → ℝ) (x y : ℕ → E) {u v : E}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {C : ℝ} (hx : ‖weightedVector s b x‖ ≤ C)
    (hy : ‖weightedVector s b y‖ ≤ C) :
    |∑ i ∈ s, b i * moment (x i) (y i) u v| ≤ 2*C := by
  rw [weighted_moment,moment,two_mul]
  refine ((Complex.abs_im_le_norm _).trans (norm_sub_le _ _)).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hx)
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hy)

theorem weighted_error (s : Finset ℕ) (b : ℕ → ℝ)
    (x y x₀ y₀ c d : ℕ → E) {u v : E}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {C : ℝ}
    (hx : ‖weightedVector s b (fun i => x i - x₀ i - c i)‖ ≤ C)
    (hy : ‖weightedVector s b (fun i => y i - y₀ i - d i)‖ ≤ C) :
    |(∑ i ∈ s, b i * moment (x i) (y i) u v) -
      (∑ i ∈ s, b i * moment (x₀ i) (y₀ i) u v) -
      (∑ i ∈ s, b i * moment (c i) (d i) u v)| ≤ 2*C := by
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (weighted_bound s b _ _ hu hv hx hy)
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [moment,inner_sub_left,Complex.sub_im]
  ring

theorem passive_error (s : Finset ℕ) (b : ℕ → ℝ)
    (x y x₀ y₀ : ℕ → F) {u v : F}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {C : ℝ}
    (hx : ‖weightedVector s b (fun i => x i - x₀ i)‖ ≤ C)
    (hy : ‖weightedVector s b (fun i => y i - y₀ i)‖ ≤ C) :
    |(∑ i ∈ s, b i * moment (x i) (y i) u v) -
      (∑ i ∈ s, b i * moment (x₀ i) (y₀ i) u v)| ≤ 2*C := by
  have he := weighted_error s b x y x₀ y₀ (fun _ => 0) (fun _ => 0) hu hv
    (C := C) (by simpa only [sub_zero] using hx) (by simpa only [sub_zero] using hy)
  simpa [moment] using he

theorem three_test_bound (s : Finset ℕ) (b f g h p q r m : ℕ → ℝ)
    {rho C D ε : ℝ} (hp : 0 < rho)
    (hf : |∑ i ∈ s, b i * f i| ≤ ε) (hg : |∑ i ∈ s, b i * g i| ≤ ε)
    (hh : |∑ i ∈ s, b i * h i| ≤ ε)
    (h₁ : |(∑ i ∈ s, b i * f i) - (∑ i ∈ s, b i * p i) - (∑ i ∈ s, b i * m i)| ≤ 2*C)
    (h₂ : |(∑ i ∈ s, b i * g i) - (∑ i ∈ s, b i * q i)| ≤ 2*D)
    (h₃ : |(∑ i ∈ s, b i * h i) - (∑ i ∈ s, b i * r i)| ≤ 2*D)
    (hc : ∀ i ∈ s, rho * p i = q i + r i) :
    |∑ i ∈ s, b i * m i| ≤ ε + 2*C + (2*ε + 4*D) / rho := by
  have he : rho * (∑ i ∈ s, b i * p i) =
      (∑ i ∈ s, b i * q i) + (∑ i ∈ s, b i * r i) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [mul_left_comm,hc i hi,mul_add]
  rw [abs_le] at hf hg hh h₁ h₂ h₃ ⊢
  have hu : |∑ i ∈ s, b i * p i| ≤ (2*ε+4*D)/rho := by
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,abs_le]
    constructor <;> linarith
  rw [abs_le] at hu
  constructor <;> linarith

end OperatorPhaseRetrieval.Three

end

/-! Disjoint earlier labels make the passive replacement errors orthogonal. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem passive_replacement (s : Finset ℕ) (b σ : ℕ → ℝ)
    (x : ℕ → E) (u : F) (v : ℕ → F)
    (hs : ∀ i ∈ s, 1 ≤ i) (hx : ∀ i ∈ s, ‖x i‖ = 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫_ℂ = 0)
    (hb : ∀ i ∈ s, |b i| * σ i = 1 / (i:ℝ))
    (hv : ∀ i ∈ s, ‖u-v i‖ ≤ 2 * σ i) :
    ‖weightedVector s b (fun i => tens (x i) u - tens (x i) (v i))‖ ≤
      2 * Real.sqrt (harm s) := by
  let a := fun i => (b i:ℂ) • tens (x i) (u-v i)
  have he (i : ℕ) : tens (x i) u - tens (x i) (v i) = tens (x i) (u-v i) := by
    unfold tens
    rw [TensorProduct.tmul_sub,Completion.coe_sub]
  have h (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i ≠ j) :
      ⟪a i,a j⟫_ℂ = 0 := by
    unfold a
    rw [inner_smul_left,inner_smul_right,tens_inner,ho i hi j hj hij,zero_mul,mul_zero,mul_zero]
  have hn (i : ℕ) (hi : i ∈ s) : ‖a i‖^2 ≤ 2^2 * (1 / (i:ℝ)) := by
    have hh : (1:ℝ) ≤ i := by exact_mod_cast hs i hi
    have hp : (0:ℝ) < i := by linarith
    have h₀ : ‖a i‖ ≤ 2 * (1 / (i:ℝ)) := by
      unfold a
      rw [norm_smul,norm_tens,hx i hi,one_mul,
        Complex.norm_real,Real.norm_eq_abs,← hb i hi,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hh hp.le)) (by norm_num)
  let : InnerProductSpace ℝ (HT E F) := InnerProductSpace.complexToReal
  have hh (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hne : i ≠ j) :
      @inner ℝ (HT E F) (Inner.rclikeToReal ℂ (HT E F)) (a i) (a j) = 0 := by
    change (⟪a i,a j⟫_ℂ).re = 0
    rw [h i hi j hj hne,Complex.zero_re]
  simp only [weightedVector,he]
  apply le_of_sq_le_sq _ (by positivity)
  have hp : 0 ≤ harm s := Finset.sum_nonneg fun _ _ => by positivity
  rw [mul_pow,Real.sq_sqrt hp,harm,Finset.mul_sum]
  exact (sum_norm_sq s a hh).trans_le (Finset.sum_le_sum hn)

end OperatorPhaseRetrieval.Three

end

/-! Averaged moments, in a form allowing a scale factor for the one-column case. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace
open Finset

structure Weights (s : Finset ℕ) where
  d : ℝ
  q : ℝ
  hd : 0 < d
  hq : 1/2 ≤ q
  upper : q ≤ 3/4
  b : ℕ → ℝ
  hs : ∀ i ∈ s, 1 ≤ i
  norm : ∀ i ∈ s, |b i| * (d*q^i) = 1/(i:ℝ)

namespace Weights
variable {s : Finset ℕ} (a : Weights s)
def scale (i : ℕ) := a.d * a.q^i
def cost := 24/a.d + 20*Real.sqrt (harm s)

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

structure Controlled (W : WhiteNoise T) (B : WhiteNoise.Intervals A) (f : C2) : Prop where
  unit : ‖f‖ ≤ 1
  gap : ∀ i ∈ s, ‖B.gap W f i‖ ≤ a.scale i
  small : ∀ i ∈ s, ‖B.gap W f i‖ ≤ 1
  tail : ∀ i ∈ s, ‖W.tail (B.D (i+1)) f‖ ≤ a.scale i

variable (B : WhiteNoise.Intervals A) (I : W.Realization A)

def actual (W : WhiteNoise T) (f g u v : C2) (i : ℕ) :=
  moment ((B.m W i).act f) ((B.m W i).act g) u v

def mainTerm (W : WhiteNoise T) (f g u v : C2) (i : ℕ) :=
  moment (W.value A (B.word W f i)) (W.value A (B.word W g i)) u v

def contracted (f : C2) (i : ℕ) :=
  contract (W.letter (B.x i)) (I.coeff (B.gap W f i))

def cross (f g u v : C2) (i : ℕ) :=
  moment (contracted B I f i) (contracted B I g i) u v

theorem active_bound {f g u v : C2} (ht : ∀ i ∈ s, B.t i = Real.sqrt i)
    (hf : a.Controlled W B f) (hg : a.Controlled W B g) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(∑ i ∈ s, a.b i * actual B W f g u v i) -
      (∑ i ∈ s, a.b i * mainTerm B W f g u v i) -
      (∑ i ∈ s, a.b i * cross B I f g u v i)| ≤ 2*a.cost := by
  have he (z : C2) (hz : a.Controlled W B z) :
      ‖weightedVector s a.b (B.remainder I z)‖ ≤ a.cost := by
    refine B.harmonic_weighted I z hz.unit s a.hs (fun i => (a.b i:ℂ)) a.hq a.upper a.hd
      ht hz.gap hz.small hz.tail ?_
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact a.norm i hi
  exact weighted_error s a.b (fun i => (B.m W i).act f) (fun i => (B.m W i).act g)
    (fun i => W.value A (B.word W f i)) (fun i => W.value A (B.word W g i))
    (contracted B I f) (contracted B I g) hu hv (he f hf) (he g hg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Passive (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  label : ℕ → E
  unit : ∀ i ∈ s, ‖label i‖ = 1
  orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪label i,label j⟫_ℂ = 0
  f : C2
  g : C2
  f₀ : ℕ → C2
  g₀ : ℕ → C2
  tailF : ∀ i ∈ s, ‖f-f₀ i‖ ≤ 2*a.scale i
  tailG : ∀ i ∈ s, ‖g-g₀ i‖ ≤ 2*a.scale i
  u : HT E C2
  v : HT E C2
  hu : ‖u‖ ≤ 1
  hv : ‖v‖ ≤ 1

variable {a}
namespace Passive
variable (p : a.Passive E)

def test (i : ℕ) := moment (tens (p.label i) p.f) (tens (p.label i) p.g) p.u p.v
def principal (i : ℕ) := moment (tens (p.label i) (p.f₀ i)) (tens (p.label i) (p.g₀ i)) p.u p.v

theorem estimate :
    |(∑ i ∈ s, a.b i * p.test i) - (∑ i ∈ s, a.b i * p.principal i)| ≤
      2 * (2 * Real.sqrt (harm s)) :=
  passive_error s a.b (fun i => tens (p.label i) p.f) (fun i => tens (p.label i) p.g)
    (fun i => tens (p.label i) (p.f₀ i)) (fun i => tens (p.label i) (p.g₀ i)) p.hu p.hv
    (passive_replacement s a.b a.scale p.label p.f p.f₀ a.hs p.unit p.orth a.norm p.tailF)
    (passive_replacement s a.b a.scale p.label p.g p.g₀ a.hs p.unit p.orth a.norm p.tailG)

end Passive

theorem averaged (p r : a.Passive E) {f g u v : C2} {ε rho : ℝ} (hp : 0 < rho)
    (ht : ∀ i ∈ s, B.t i = Real.sqrt i)
    (hf : a.Controlled W B f) (hg : a.Controlled W B g) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h₁ : |∑ i ∈ s, a.b i * actual B W f g u v i| ≤ ε)
    (h₂ : |∑ i ∈ s, a.b i * p.test i| ≤ ε)
    (h₃ : |∑ i ∈ s, a.b i * r.test i| ≤ ε)
    (hc : ∀ i ∈ s, rho * mainTerm B W f g u v i = p.principal i + r.principal i) :
    |∑ i ∈ s, a.b i * cross B I f g u v i| ≤
      ε + 2*a.cost + (2*ε + 4*(2*Real.sqrt (harm s))) / rho :=
  three_test_bound s a.b _ _ _ _ _ _ _ hp h₁ h₂ h₃
    (a.active_bound B I ht hf hg hu hv) p.estimate r.estimate hc

end Weights
end OperatorPhaseRetrieval.Three

end
