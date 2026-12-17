import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import OperatorPhaseRetrieval.BlockRotation

/-! The two unitary rows used in both groups of the construction. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def pairedRow (a b : ℂ) (u v : E) := a • u + b • v
def pairedMate (a b : ℂ) (u v : E) := (-star b) • u + star a • v

theorem row_inverse (a b : ℂ) (h : star a * a + star b * b = 1) (u v : E) :
    star a • pairedRow a b u v - b • pairedMate a b u v = u ∧
    star b • pairedRow a b u v + a • pairedMate a b u v = v := by
  constructor
  · calc
      _ = (star a * a + star b * b) • u := by unfold pairedRow pairedMate; module
      _ = u := by rw [h, one_smul]
  · calc
      _ = (star a * a + star b * b) • v := by unfold pairedRow pairedMate; module
      _ = v := by rw [h, one_smul]

theorem row_onto (a b : ℂ) (h : star a * a + star b * b = 1) (x y : E) :
    ∃ u v, pairedRow a b u v = x ∧ pairedMate a b u v = y := by
  refine ⟨star a • x - b • y, star b • x + a • y, ?_, ?_⟩
  · calc
      _ = (star a * a + star b * b) • x := by unfold pairedRow; module
      _ = x := by rw [h, one_smul]
  · calc
      _ = (star a * a + star b * b) • y := by unfold pairedMate; module
      _ = y := by rw [h, one_smul]

/-- Pullbacks of the three principal terms satisfy the same relation. -/
theorem rows_cancel (a b : ℂ) (u v : E) :
    ((2 * a.re : ℝ) : ℂ) • u = pairedRow a b u v + pairedRow (star a) (-b) u v := by
  have he : ((2 * a.re : ℝ) : ℂ) = a + star a := by
    apply Complex.ext <;> simp
    ring
  rw [he]
  unfold pairedRow
  module

theorem adjoint_rows_cancel (a b : ℂ) (w : E) :
    ((2 * a.re : ℝ) : ℂ) • w = star a • w + a • w ∧
      star b • w + star (-b) • w = 0 := by
  have h := rows_cancel a 0 w (0 : E)
  simp only [pairedRow, zero_smul, neg_zero, add_zero] at h
  exact ⟨h.trans (add_comm _ _), by simp⟩

theorem complex_angle (b d : ℝ × ℝ) :
    let z := (b.1 : ℂ) + Complex.I * d.1
    let w := (b.2 : ℂ) + Complex.I * d.2
    z * Complex.I * star w - w * Complex.I * star z =
      ((2 * (b.1 * d.2 - b.2 * d.1) : ℝ) : ℂ) := by
  dsimp
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

def detRow (x y : ℝ × ℝ) := x.1*y.2 - x.2*y.1

theorem complex_phase_survives (p q : ℝ × ℝ) (α d : ℝ) (hd : d ≠ 0)
    (ha : α ≠ 0) (hp : detRow p q ≠ 0) :
    let b := d • (p - (2*α) • q)
    let e := (-d) • p
    let z := (b.1 : ℂ) + Complex.I * e.1
    let w := (b.2 : ℂ) + Complex.I * e.2
    z * Complex.I * star w - w * Complex.I * star z ≠ 0 := by
  intro b e z w
  have hh : detRow b e = -2 * d^2 * α * detRow p q := by
    simp [b, e, detRow]
    ring
  have hn : detRow b e ≠ 0 := by rw [hh]; exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) ha) hp
  have he : z * Complex.I * star w - w * Complex.I * star z =
      ((2 * detRow b e : ℝ) : ℂ) := complex_angle b e
  rw [he]
  exact_mod_cast mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hn

end OperatorPhaseRetrieval.Three

end

/-! The two rows form an actual unitary also on infinite dimensional summands. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem row_inner (a b : ℂ) (h : star a * a + star b * b = 1) (u v x y : E) :
    ⟪pairedRow a b u v, pairedRow a b x y⟫_ℂ +
    ⟪pairedMate a b u v, pairedMate a b x y⟫_ℂ =
    ⟪u,x⟫_ℂ + ⟪v,y⟫_ℂ := by
  simp only [pairedRow, pairedMate, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_neg, star_star]
  linear_combination (⟪u,x⟫_ℂ + ⟪v,y⟫_ℂ) * h

def rotationLinear (a b : ℂ) : SumL2 E →ₗ[ℂ] SumL2 E where
  toFun x := pairL2 (pairedRow a b x.fst x.snd) (pairedMate a b x.fst x.snd)
  map_add' x y := by
    apply sum_ext <;> simp only [WithLp.add_fst, WithLp.add_snd, pairL2_fst,
      pairL2_snd, pairedRow, pairedMate] <;> module
  map_smul' c x := by
    apply sum_ext <;> simp only [RingHom.id_apply, WithLp.smul_fst, WithLp.smul_snd,
      pairL2_fst, pairL2_snd, pairedRow, pairedMate] <;> module

def rotation (a b : ℂ) (h : star a * a + star b * b = 1) :
    SumL2 E ≃ₗᵢ[ℂ] SumL2 E :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := rotationLinear a b
      norm_map' := by
        intro x
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
        congr 2
        simp only [WithLp.prod_inner_apply]
        exact row_inner a b h x.fst x.snd x.fst x.snd }
    (by
      intro x
      obtain ⟨u,v,hu,hv⟩ := row_onto a b h x.fst x.snd
      exact ⟨pairL2 u v, sum_ext hu hv⟩)

def alpha (r : Bool) : ℂ :=
  if r then (1 + Complex.I) / (2 * (Real.sqrt 2 : ℂ)) else 1/2

def beta : ℂ := (Real.sqrt 3 : ℂ)/2

theorem alpha_beta (r : Bool) : star (alpha r) * alpha r + star beta * beta = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  cases r
  · simp [alpha, beta]
    linear_combination h3 / 4
  · simp [alpha, beta]
    field_simp
    ring_nf
    rw [h2, h3, Complex.I_sq]
    norm_num

theorem alpha_beta_other (r : Bool) :
    star (star (alpha r)) * star (alpha r) + star (-beta) * (-beta) = 1 := by
  simpa only [star_star, star_neg, neg_mul_neg, mul_comm] using alpha_beta r

theorem active_weight_pos (r : Bool) : 0 < 2 * (alpha r).re := by
  cases r <;> simp [alpha, Complex.div_re, Complex.normSq_apply]

end OperatorPhaseRetrieval.Three

end

/-! Any two complementary rows control both entries of a double summand. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

theorem beta_energy : ‖beta‖^2 = 3/4 := by
  rw [beta,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem alpha_energy (r : Bool) : ‖alpha r‖^2 = 1/4 := by
  have he := alpha_beta r
  have ha := congrArg Complex.re he
  rw [← Complex.normSq_eq_norm_sq] at *
  simp [Complex.normSq_apply,Complex.mul_re] at ha ⊢
  have hb := beta_energy
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hb
  linarith

theorem skew_energy (r : Bool) : ‖alpha r - star (alpha r)‖^2 ≤ 1/2 := by
  cases r
  · norm_num [alpha]
  · have hh : alpha true - star (alpha true) = Complex.I / (Real.sqrt 2 : ℂ) := by
      simp [alpha]; ring
    rw [hh,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem row_frame_single (a b : ℂ) (ha : ‖a‖^2 = 3/4) (hb : ‖b‖^2 = 1/4) (u v : E) :
    (‖u‖^2 + ‖v‖^2) / 5 ≤ ‖a • u + b • v‖^2 + ‖v‖^2 := by
  have h := norm_sub_norm_le (a • u) (-(b • v))
  rw [norm_neg,sub_neg_eq_add] at h
  have he : ‖a • u‖ ≤ ‖a • u + b • v‖ + ‖b • v‖ := by linarith
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) he 2
  have h₂ : ‖a • u‖^2 = 3/4 * ‖u‖^2 := by rw [norm_smul,mul_pow,ha]
  have h₃ : ‖b • v‖^2 = 1/4 * ‖v‖^2 := by rw [norm_smul,mul_pow,hb]
  nlinarith only [h₁,h₂,h₃,sq_nonneg (‖a • u + b • v‖ - ‖b • v‖),
    sq_nonneg ‖u‖,sq_nonneg ‖v‖]

theorem frame_mixed (r : Bool) (u v : E) :
    (‖u‖^2 + ‖v‖^2) / 5 ≤ ‖pairedMate (alpha r) beta u v‖^2 +
      ‖pairedMate (star (alpha r)) (-beta) u v‖^2 := by
  let x := star beta • u
  let y := star (alpha r) • v
  let z := alpha r • v
  have hx : ‖x‖^2 = 3/4 * ‖u‖^2 := by simp only [x,norm_smul,norm_star,mul_pow,beta_energy]
  have hy : ‖y‖^2 = 1/4 * ‖v‖^2 := by simp only [y,norm_smul,norm_star,mul_pow,alpha_energy]
  have hz : ‖z‖^2 = 1/4 * ‖v‖^2 := by simp only [z,norm_smul,mul_pow,alpha_energy]
  have hd : ‖z-y‖^2 ≤ 1/2 * ‖v‖^2 := by
    dsimp [z,y]
    rw [← sub_smul,norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right (skew_energy r) (sq_nonneg _)
  have he : 0 ≤ ‖(5/3 : ℝ) • x + (z-y)‖^2 := sq_nonneg _
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  rw [norm_add_sq_real,real_inner_smul_left,inner_sub_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5/3),mul_pow] at he
  simp only [pairedMate,star_neg,star_star,neg_neg,neg_smul]
  change _ ≤ ‖-x + y‖^2 + ‖x + z‖^2
  rw [norm_add_sq_real, norm_add_sq_real, inner_neg_left,norm_neg]
  linarith [sq_nonneg ‖u‖]

end OperatorPhaseRetrieval.Three

end

/-! Rotating two copies of a Hilbert subspace and fixing their orthogonal
complement. The cubic identity handles a nonsurjective partial isometry. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Skew (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  K : E →L[ℂ] E
  cubic : ∀ x, K (K (K x)) = - K x
  skew : ∀ x y, ⟪K x,y⟫_ℂ = - ⟪x,K y⟫_ℂ

namespace Skew
variable (S : Skew E)

def turn (a d : ℝ) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E + (d:ℂ) • S.K + (1-(a:ℂ)) • (S.K.comp S.K)

theorem turn_apply (a d : ℝ) (x : E) :
    S.turn a d x = x + (d:ℂ) • S.K x + (1-(a:ℂ)) • S.K (S.K x) := rfl

theorem reverse (a d : ℝ) (h : a^2+d^2=1) (x : E) :
    S.turn a (-d) (S.turn a d x) = x := by
  have he : (a:ℂ)^2+(d:ℂ)^2=1 := by exact_mod_cast h
  simp only [turn_apply,Complex.ofReal_neg,map_add,map_smul,S.cubic,map_neg]
  trans x + (1-((a:ℂ)^2+(d:ℂ)^2)) • S.K (S.K x)
  · module
  · rw [he,sub_self,zero_smul,add_zero]

theorem turn_pair (a d : ℝ) (x y : E) :
    ⟪S.turn a d x,y⟫_ℂ = ⟪x,S.turn a (-d) y⟫_ℂ := by
  simp only [turn_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    S.skew,map_sub,map_one,Complex.conj_ofReal,Complex.ofReal_neg]
  ring

def rotation (a d : ℝ) (h : a^2+d^2=1) : E ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (S.turn a d).toLinearMap
      norm_map' := by
        intro x
        change ‖S.turn a d x‖ = ‖x‖
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),S.turn_pair,S.reverse _ _ h,inner_self_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)] }
    (by
      intro y
      refine ⟨S.turn a (-d) y,?_⟩
      change S.turn a d (S.turn a (-d) y) = y
      simpa only [neg_neg] using S.reverse a (-d) (by rwa [neg_sq]) y)

end Skew
end OperatorPhaseRetrieval.Three

end
