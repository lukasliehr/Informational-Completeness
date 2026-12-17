import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic.Positivity
import OperatorPhaseRetrieval.Three.Rotations

/-! Real area and the strict estimate for group zero. -/
noncomputable section
open scoped InnerProductSpace TensorProduct
namespace OperatorPhaseRetrieval.Three

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def area (x y : E) : ℝ := Real.sqrt (‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2)

def alt (x y : E) : E ⊗[ℝ] E := x ⊗ₜ[ℝ] y - y ⊗ₜ[ℝ] x

theorem det_nonneg (x y : E) : 0 ≤ ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2 := by
  have h := norm_inner_le_norm (𝕜 := ℝ) x y
  rw [Real.norm_eq_abs] at h
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at ht
  exact sub_nonneg.mpr ht

theorem area_sq (x y : E) : area x y ^ 2 = ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2 :=
  Real.sq_sqrt (det_nonneg x y)

theorem alt_norm (x y : E) : ‖alt x y‖ = Real.sqrt 2 * area x y := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold area; positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), area_sq]
  unfold alt
  rw [norm_sub_sq_real, TensorProduct.inner_tmul, real_inner_comm x y,
    TensorProduct.norm_tmul, TensorProduct.norm_tmul]
  ring

theorem alt_rows (u₁ u₂ v₁ v₂ : E) (s c : ℝ) :
    alt ((-s) • u₁ + c • v₁) ((-s) • u₂ + c • v₂) +
    alt (s • u₁ + c • v₁) (s • u₂ + c • v₂) =
      (2*s^2) • alt u₁ u₂ + (2*c^2) • alt v₁ v₂ := by
  simp only [alt, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  module

theorem area_rows (u₁ u₂ v₁ v₂ : E) (s : ℝ) (hs : s^2 = 3/4) :
    (3/2 : ℝ) * area u₁ u₂ + (1/2 : ℝ) * area v₁ v₂ ≤
      area ((-s) • u₁ + (1/2 : ℝ) • v₁) ((-s) • u₂ + (1/2 : ℝ) • v₂) +
      area (s • u₁ + (1/2 : ℝ) • v₁) (s • u₂ + (1/2 : ℝ) • v₂) +
      area v₁ v₂ := by
  let c : ℝ := 1/2
  have h := norm_add_le (alt ((-s) • u₁ + c • v₁) ((-s) • u₂ + c • v₂))
    (alt (s • u₁ + c • v₁) (s • u₂ + c • v₂))
  rw [alt_rows] at h
  have ha := norm_sub_norm_le ((2*s^2) • alt u₁ u₂) (-(2*c^2) • alt v₁ v₂)
  rw [neg_smul, norm_neg, sub_neg_eq_add, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at ha
  have hb := ha.trans h
  simp only [alt_norm, hs, c] at hb
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp
  linarith

theorem area_change (x y : E) (a b c d : ℝ) :
    area (a • x + b • y) (c • x + d • y) = |a*d-b*c| * area x y := by
  have h : alt (a • x + b • y) (c • x + d • y) = (a*d-b*c) • alt x y := by
    simp only [alt, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  apply mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
  rw [← alt_norm, h, norm_smul, Real.norm_eq_abs, alt_norm]
  ring

theorem area_perturb (x y z w : E) :
    area x y - area z w ≤ ‖x-z‖ * ‖y‖ + ‖z‖ * ‖y-w‖ := by
  have hab (u v : E) : area u v ≤ ‖u‖ * ‖v‖ := by
    apply (sq_le_sq₀ (by unfold area; positivity) (by positivity)).mp
    rw [area_sq, mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  have he : alt x y - alt z w = alt (x-z) y + alt z (y-w) := by
    simp only [alt, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  have ht := norm_sub_norm_le (alt x y) (alt z w)
  rw [he] at ht
  have h := ht.trans (norm_add_le _ _)
  simp only [alt_norm] at h
  rw [← mul_sub, ← mul_add] at h
  exact ((mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp h).trans
    (add_le_add (hab _ _) (hab _ _))

end OperatorPhaseRetrieval.Three

end

/-! Real 2 by 2 Gram matrices. This file uses scalar entries so membership of
the positive cone can be proved by the real Cauchy inequality alone. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three

structure Gram where
  a : ℝ
  b : ℝ
  r : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hdet : 0 ≤ a*b - r^2

namespace Gram

def det (x : Gram) : ℝ := x.a*x.b - x.r^2
def vol (x : Gram) := Real.sqrt x.det
def mix (x y : Gram) := x.a*y.b + x.b*y.a - 2*x.r*y.r

theorem vol_sq (x : Gram) : x.vol^2 = x.det := Real.sq_sqrt x.hdet
theorem vol_nonneg (x : Gram) : 0 ≤ x.vol := Real.sqrt_nonneg _

theorem mixed_ge (x y : Gram) : 2 * x.vol * y.vol ≤ mix x y := by
  let t := x.vol * y.vol + x.r * y.r
  have hx : x.vol^2 + x.r^2 = x.a*x.b := by rw [vol_sq, det]; ring
  have hy : y.vol^2 + y.r^2 = y.a*y.b := by rw [vol_sq, det]; ring
  have hcs : t^2 ≤ (x.a*y.b) * (x.b*y.a) := by
    calc
      _ ≤ (x.vol^2+x.r^2)*(y.vol^2+y.r^2) := by
        dsimp [t]
        nlinarith only [sq_nonneg (x.vol*y.r - x.r*y.vol)]
      _ = _ := by rw [hx, hy]; ring
  have h1 := mul_nonneg x.ha y.hb
  have h2 := mul_nonneg x.hb y.ha
  have ht : 2*t ≤ x.a*y.b + x.b*y.a := by
    apply le_of_sq_le_sq _ (add_nonneg h1 h2)
    nlinarith only [sq_nonneg (x.a*y.b - x.b*y.a), hcs]
  unfold mix
  dsimp [t] at ht
  linarith

def stack (x y : Gram) : Gram where
  a := x.a + y.a
  b := x.b + y.b
  r := x.r + y.r
  ha := add_nonneg x.ha y.ha
  hb := add_nonneg x.hb y.hb
  hdet := by
    have hh := le_trans (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      x.vol_nonneg) y.vol_nonneg) (mixed_ge x y)
    unfold mix at hh
    linarith [x.hdet, y.hdet]

theorem det_stack (x y : Gram) : (stack x y).det = x.det + y.det + mix x y := by
  simp only [det, stack, mix]
  ring

theorem vol_stack (x y : Gram) : x.vol + y.vol ≤ (stack x y).vol := by
  apply le_of_sq_le_sq _ (vol_nonneg _)
  rw [add_sq, vol_sq, vol_sq, vol_sq, det_stack]
  linarith [mixed_ge x y]

theorem mixed_stack_le (x y : Gram) : mix (stack x y) x ≤ 2 * (stack x y).det := by
  have hh := le_trans (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    x.vol_nonneg) y.vol_nonneg) (mixed_ge x y)
  simp only [mix, det, stack] at *
  linarith [y.hdet]

/-- The two inequalities express H = D + H' and K = D + K' with
H + K dominating a multiple of the identity. -/
theorem shared_trace_bound (d x y : Gram)
    (hl : (d.a + d.b)/8 ≤ mix (stack d x) d + mix (stack d y) d) :
    Real.sqrt (d.a + d.b) ≤ 4 * ((stack d x).vol + (stack d y).vol) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) (add_nonneg (vol_nonneg _) (vol_nonneg _)), ?_⟩
  have h := add_le_add (mixed_stack_le d x) (mixed_stack_le d y)
  rw [← vol_sq, ← vol_sq] at h
  nlinarith only [hl, h, mul_nonneg (vol_nonneg (stack d x)) (vol_nonneg (stack d y))]

end Gram

/-- Scalar form of the absorption, with a possible sum of errors e. -/
theorem area_absorption {B P F e : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hupper : B ≤ P + F + e)
    (hlower : (1 + 16 * (1/100 : ℝ)) * B ≥
      3/2 * (1-(1/100 : ℝ)^2) * P + 2 * F) :
    B ≤ 5 * e := by
  linarith

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def columns (x y : E) : Gram :=
  ⟨‖x‖^2, ‖y‖^2, ⟪x,y⟫_ℝ, sq_nonneg _, sq_nonneg _, det_nonneg _ _⟩

end OperatorPhaseRetrieval.Three

end

/-! Quadratic separation and shared blocks of two real two-column Grams. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three.Gram

def eval (g : Gram) (x y : ℝ) : ℝ := g.a*x^2 + 2*g.r*x*y + g.b*y^2
def mass (g : Gram) := Real.sqrt (g.a + g.b)

theorem mass_nonneg (g : Gram) : 0 ≤ g.mass := Real.sqrt_nonneg _
theorem mass_sq (g : Gram) : g.mass ^ 2 = g.a + g.b :=
  Real.sq_sqrt (add_nonneg g.ha g.hb)

theorem eval_stack (g h : Gram) (x y : ℝ) :
    (stack g h).eval x y = g.eval x y + h.eval x y := by
  simp only [stack,eval]; ring

theorem eval_psd {a b r : ℝ} (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*r*x*y + b*y^2) :
    0 ≤ a*b - r^2 := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hb : 0 ≤ b := by simpa using h 0 1
  rcases ha.eq_or_lt with ha|ha
  · rcases hb.eq_or_lt with hb|hb
    · have h' := h r (-1)
      rw [← ha,← hb] at h' ⊢
      nlinarith
    · apply nonneg_of_mul_nonneg_right _ hb
      nlinarith only [h b (-r)]
  · apply nonneg_of_mul_nonneg_right _ ha
    nlinarith only [h (-r) a]

def Separated (g h : Gram) : Prop :=
  ∀ x y : ℝ, (x^2 + y^2) / 8 ≤ g.eval x y + h.eval x y

theorem Separated.mix_lower {g h : Gram} (hs : g.Separated h) (d : Gram) :
    (d.a + d.b)/8 ≤ g.mix d + h.mix d := by
  have he (x y : ℝ) :
      0 ≤ (g.a+h.a-1/8)*x^2 + 2*(g.r+h.r)*x*y + (g.b+h.b-1/8)*y^2 := by
    have hh := hs x y
    unfold eval at hh
    linarith
  let k : Gram := ⟨_,_,_,by simpa using he 1 0, by simpa using he 0 1,eval_psd he⟩
  have hh : 0 ≤ k.mix d := (mul_nonneg (mul_nonneg (by norm_num) k.vol_nonneg)
    d.vol_nonneg).trans (mixed_ge k d)
  simp only [k,mix] at hh ⊢
  linarith

theorem shared_mass {d g h : Gram} (hs : g.Separated h)
    (hg : ∃ x, g = stack d x) (hh : ∃ y, h = stack d y) :
    d.mass ≤ 4 * (g.vol + h.vol) := by
  obtain ⟨x,rfl⟩ := hg
  obtain ⟨y,rfl⟩ := hh
  exact shared_trace_bound d x y (hs.mix_lower d)

theorem stack_comm (x y : Gram) : x.stack y = y.stack x := by
  simp only [stack,add_comm]
theorem stack_assoc (x y z : Gram) : (x.stack y).stack z = x.stack (y.stack z) := by
  simp only [stack,add_assoc]

end OperatorPhaseRetrieval.Three.Gram

end

/-! Absorption at all three settings. We use the entire private block D, which
contains F, L and Y, for both the upper area bound and the shared trace bound. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Gram

abbrev Triple := Fin 3 → Gram

def assembled (R D : Triple) (i : Fin 3) : Gram :=
  (R i).stack ((D (i+1)).stack (D (i+2)))

theorem shared (R D : Triple) (i : Fin 3) :
    (∃ x, assembled R D (i+1) = (D i).stack x) ∧
    (∃ y, assembled R D (i+2) = (D i).stack y) := by
  have he : i+1+2 = i ∧ i+2+1 = i := by revert i; decide
  unfold assembled
  rw [he.1,he.2]
  constructor
  · rw [← stack_assoc,stack_comm]
    exact ⟨_,rfl⟩
  · rw [stack_comm (D i),← stack_assoc,stack_comm]
    exact ⟨_,rfl⟩

theorem private_mass_bound (R D : Triple)
    (hs : Pairwise fun i j => (assembled R D i).Separated (assembled R D j)) :
    ∑ i, (D i).mass ≤ 8 * ∑ i, (assembled R D i).vol := by
  have h (i : Fin 3) : (D i).mass ≤
      4 * ((assembled R D (i+1)).vol + (assembled R D (i+2)).vol) :=
    shared_mass (hs (show i+1 ≠ i+2 by revert i; decide)) (shared R D i).1 (shared R D i).2
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hh ⊢
  norm_num [show (1:Fin 3)+2 = 0 by decide,show (2:Fin 3)+1 = 0 by decide,
    show (2:Fin 3)+2 = 1 by decide,show (1:Fin 3)+1 = 2 by decide] at hh
  linarith

theorem assembled_area (R D : Triple) : (∑ i, (R i).vol) + 2 * ∑ i, (D i).vol ≤
    ∑ i, (assembled R D i).vol := by
  have h (i : Fin 3) : (R i).vol + ((D (i+1)).vol + (D (i+2)).vol) ≤
      (assembled R D i).vol :=
    (add_le_add le_rfl (vol_stack _ _)).trans (vol_stack _ _)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Fin.sum_univ_three] at hh ⊢
  norm_num [show (1:Fin 3)+2 = 0 by decide,show (2:Fin 3)+1 = 0 by decide,
    show (2:Fin 3)+2 = 1 by decide,show (1:Fin 3)+1 = 2 by decide] at hh
  linarith

/-- R is the rotated block, S the original block, P the group-zero T coordinate.
The bound is valid also with a positive aggregate error. -/
theorem absorb (R D S P : Triple) {e : ℝ}
    (hs : Pairwise fun i j => (assembled R D i).Separated (assembled R D j))
    (hrow : 3/2 * ∑ i, (P i).vol ≤ ∑ i, (S i).vol)
    (hrot : ∀ i, (1-(1/100 : ℝ)^2) * (S i).vol ≤ (R i).vol + 2/100 * (D i).mass)
    (hupper : ∑ i, (assembled R D i).vol ≤ (∑ i, (P i).vol) + (∑ i, (D i).vol) + e) :
    ∑ i, (assembled R D i).vol ≤ 5 * e := by
  apply area_absorption (Finset.sum_nonneg fun i _ => vol_nonneg _)
    (Finset.sum_nonneg fun i _ => vol_nonneg _) hupper
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrot i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  linarith [assembled_area R D, private_mass_bound R D hs]

end OperatorPhaseRetrieval.Three.Gram

end

/-! A kernel direction of a singular real Gram. -/

noncomputable section
namespace OperatorPhaseRetrieval.Three
namespace Gram

def Along (g : Gram) (p : ℝ × ℝ) : Prop := g.eval p.2 (-p.1) = 0

theorem direction {g : Gram} (hz : g.vol = 0) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ g.Along p := by
  have hd := g.vol_sq
  rw [hz,det] at hd
  by_cases ha : g.a = 0
  · exact ⟨(0,1),by simp,by simp [Along,eval,ha]⟩
  · refine ⟨(g.a,g.r),fun h => ha (congrArg Prod.fst h),?_⟩
    simp only [Along,eval]
    linear_combination -g.a * hd

end Gram
end OperatorPhaseRetrieval.Three

end

/-! From real Gram matrices to rows on each summand. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eval_columns (u v : E) (x y : ℝ) :
    (columns u v).eval x y = ‖x • u + y • v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  simp only [columns,Gram.eval]
  ring

theorem rotated_area (u v x y : E) {a m : ℝ} (ha : a^2 = 1 - (1/100 : ℝ)^2)
    (hu : ‖a • u - (1/100 : ℝ) • x‖ ≤ 1) (hv : ‖a • v‖ ≤ 1)
    (hx : ‖x‖ ≤ m) (hy : ‖y‖ ≤ m) :
    (1-(1/100 : ℝ)^2) * area u v ≤
      area (a • u - (1/100 : ℝ) • x) (a • v - (1/100 : ℝ) • y) + 2/100 * m := by
  have hh := area_perturb (a • u) (a • v) (a • u - (1/100 : ℝ) • x)
    (a • v - (1/100 : ℝ) • y)
  rw [sub_sub_cancel,sub_sub_cancel,norm_smul,norm_smul (1/100 : ℝ),
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/100)] at hh
  have he := area_change u v a 0 0 a
  rw [zero_smul,zero_smul,add_zero,zero_add,zero_mul,sub_zero,← pow_two,
    abs_of_nonneg (sq_nonneg a),ha] at he
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_left hv (norm_nonneg x),
    mul_le_mul_of_nonneg_right hu (norm_nonneg y)]

end OperatorPhaseRetrieval.Three

end

/-! The group-one phase forces a nonzero complex angular form. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def crossRow (q : ℝ × ℝ) (x y : E) := (q.2 : ℂ) • x - (q.1 : ℂ) • y

theorem row_unique {q r : ℝ × ℝ} (hd : detRow q r ≠ 0) {x y x' y' : E}
    (h : crossRow q x y = crossRow q x' y') (g : crossRow r x y = crossRow r x' y') :
    x = x' ∧ y = y' := by
  have hn : (detRow q r : ℂ) ≠ 0 := by exact_mod_cast hd
  have hc : (detRow q r : ℂ) = q.1*(r.2:ℂ)-q.2*(r.1:ℂ) := by simp [detRow]
  constructor
  · apply smul_right_injective E hn
    calc
      _ = (q.1:ℂ) • crossRow r x y - (r.1:ℂ) • crossRow q x y := by
        rw [hc]; unfold crossRow; module
      _ = _ := by rw [h,g,hc]; unfold crossRow; module
  · apply smul_right_injective E hn
    calc
      _ = (q.2:ℂ) • crossRow r x y - (r.2:ℂ) • crossRow q x y := by
        rw [hc]; unfold crossRow; module
      _ = _ := by rw [h,g,hc]; unfold crossRow; module

def phaseEntry (d a x y : ℝ) : ℂ :=
  ((d * (x - 2*a*y) : ℝ) : ℂ) + Complex.I * ((-d*x : ℝ) : ℂ)

theorem phase_factor {p q r : ℝ × ℝ} {d : ℝ}
    (hd : d ≠ 0) (hpq : detRow p q ≠ 0) (hpr : detRow p r ≠ 0) (hqr : detRow q r ≠ 0)
    {x y w : E}
    (hq : crossRow q x y = ((d:ℂ) * (1-Complex.I) * (detRow p q:ℂ)) • w)
    (hr : crossRow r x y = (-(d:ℂ) * (1+Complex.I) * (detRow p r:ℂ)) • w) :
    ∃ z t : ℂ, x = z • w ∧ y = t • w ∧
      z * Complex.I * star t - t * Complex.I * star z ≠ 0 := by
  let a := detRow p r / detRow q r
  let z := phaseEntry d a p.1 q.1
  let t := phaseEntry d a p.2 q.2
  have ha : a ≠ 0 := div_ne_zero hpr hqr
  have he : (a:ℂ) * (detRow q r:ℂ) = (detRow p r:ℂ) := by
    exact_mod_cast div_mul_cancel₀ (detRow p r) hqr
  have h₁ : crossRow q x y = crossRow q (z • w) (t • w) := by
    rw [hq,crossRow,smul_smul,smul_smul,← sub_smul]
    congr 1
    simp [z,t,phaseEntry,detRow]
    ring
  have h₂ : crossRow r x y = crossRow r (z • w) (t • w) := by
    rw [hr,crossRow,smul_smul,smul_smul,← sub_smul]
    congr 1
    simp [z,t,phaseEntry,detRow] at he ⊢
    linear_combination 2 * (d:ℂ) * he
  exact ⟨z,t,(row_unique hqr h₁ h₂).1,(row_unique hqr h₁ h₂).2,
    complex_phase_survives p q a d hd ha hpq⟩

theorem crossRow_eq {p q : ℝ × ℝ} (x y w : E) (s d : ℂ) (hs : s ≠ 0)
    (h : crossRow q (s • x + d • ((p.1:ℂ) • w)) (s • y + d • ((p.2:ℂ) • w)) = 0) :
    crossRow q x y = (-d / s * (detRow p q:ℂ)) • w := by
  apply smul_right_injective E hs
  dsimp only
  rw [smul_smul,← mul_assoc,mul_div_cancel₀ _ hs]
  have he : s • crossRow q x y + (d * (detRow p q:ℂ)) • w = 0 := by
    rw [← h]
    simp only [crossRow,detRow,Complex.ofReal_sub,Complex.ofReal_mul]
    module
  rw [neg_mul,neg_smul]
  exact eq_neg_of_add_eq_zero_left he

end OperatorPhaseRetrieval.Three

end

/-! Uniform strictness of the area bound on columns in orthogonal copies. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Gram
open Finset

def diagonal (x y : ℝ) : Gram :=
  ⟨x^2,y^2,0,sq_nonneg _,sq_nonneg _,by simp; positivity⟩

theorem diagonal_vol {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (diagonal x y).vol = x*y := by
  unfold vol det
  simp only [diagonal,zero_pow (by decide : 2 ≠ 0),sub_zero,← mul_pow]
  exact Real.sqrt_sq (mul_nonneg hx hy)

theorem diagonal_assembled {X Y R S D E : Fin 3 → ℝ}
    (hx : ∀ i, (X i)^2 = (R i)^2 + (D (i+1))^2 + (D (i+2))^2)
    (hy : ∀ i, (Y i)^2 = (S i)^2 + (E (i+1))^2 + (E (i+2))^2) :
    assembled (fun i => diagonal (R i) (S i)) (fun i => diagonal (D i) (E i)) =
      (fun i => diagonal (X i) (Y i)) := by
  funext i
  simp only [assembled,diagonal,stack,hx,hy,add_zero,add_assoc]

theorem diagonal_sep {x y a b : ℝ} (hx : 1/8 ≤ x^2+a^2) (hy : 1/8 ≤ y^2+b^2) :
    (diagonal x y).Separated (diagonal a b) := by
  intro u v
  simp only [eval,diagonal]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg u),
    mul_le_mul_of_nonneg_right hy (sq_nonneg v)]

theorem diagonal_lower {x y : Fin 3 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : Pairwise fun i j => (diagonal (x i) (y i)).Separated (diagonal (x j) (y j))) :
    1/16 ≤ ∑ i, x i * y i := by
  have ha {i j : Fin 3} (h : i ≠ j) : 1/4 ≤ x i ∨ 1/4 ≤ x j := by
    have hh := hs h 1 0
    simp only [eval,diagonal] at hh
    by_contra! h'
    nlinarith [hx i,hx j,h'.1,h'.2]
  have hb {i j : Fin 3} (h : i ≠ j) : 1/4 ≤ y i ∨ 1/4 ≤ y j := by
    have hh := hs h 0 1
    simp only [eval,diagonal] at hh
    by_contra! h'
    nlinarith [hy i,hy j,h'.1,h'.2]
  have hc : ∃ i, 1/4 ≤ x i ∧ 1/4 ≤ y i := by
    have h₁ := ha (show (0:Fin 3) ≠ 1 by decide)
    have h₂ := ha (show (0:Fin 3) ≠ 2 by decide)
    have h₃ := ha (show (1:Fin 3) ≠ 2 by decide)
    have h₄ := hb (show (0:Fin 3) ≠ 1 by decide)
    have h₅ := hb (show (0:Fin 3) ≠ 2 by decide)
    have h₆ := hb (show (1:Fin 3) ≠ 2 by decide)
    by_contra! hn
    have := hn 0
    have := hn 1
    have := hn 2
    grind
  obtain ⟨i,hi,hj⟩ := hc
  refine le_trans ?_ (single_le_sum (f := fun j => x j * y j)
    (fun j _ => mul_nonneg (hx _) (hy _)) (mem_univ i))
  nlinarith

theorem product_perturb {s t a b d e : ℝ} (ht : t ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h₁ : s ≤ a + 1/100*d) (h₂ : t ≤ b + 1/100*e) (ht' : 0 ≤ t) :
    s*t ≤ a*b + 2/100*(diagonal d e).mass := by
  let m := (diagonal d e).mass
  have hm : m^2 = d^2 + e^2 := (diagonal d e).mass_sq
  have hn : 0 ≤ m := mass_nonneg _
  have hx : d ≤ m := le_of_sq_le_sq (by linarith [sq_nonneg e]) hn
  have hy : e ≤ m := le_of_sq_le_sq (by linarith [sq_nonneg d]) hn
  change _ ≤ _ + 2/100*m
  linarith only [hx,hy,mul_le_mul_of_nonneg_right h₁ ht',mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_left ht hd,mul_le_mul_of_nonneg_right ha' he]

end OperatorPhaseRetrieval.Three.Gram

end
