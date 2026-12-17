import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import OperatorPhaseRetrieval.Three.Bounds

/-! A dimension-free gap when the two columns are put in orthogonal copies. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem mixCos_pos : 0 < mixCos := Real.sqrt_pos.mpr (by norm_num [delta])
theorem mixCos_le : mixCos ≤ 1 := by nlinarith [mixing_unit,sq_nonneg delta]

namespace Construction
variable (C : Construction)

theorem rotation_le (i : Fin 3) (z : C2) : ‖C.rot i z‖ ≤ ‖z‖ := by
  apply le_trans _ (C.Q_norm i false z)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [C.Q_false_sq]
  linarith [sq_nonneg ‖C.privatePart (i+1) z‖,sq_nonneg ‖C.privatePart (i+2) z‖]

theorem rotation_diff (i : Fin 3) (z : C2) :
    mixCos * ‖C.M.sPart i z‖ ≤ ‖C.rot i z‖ + 1/100 * ‖C.privatePart i z‖ := by
  have hh := norm_sub_norm_le ((mixCos:ℂ) • C.M.sPart i z)
    ((delta:ℂ) • (C.routes i).swapIn.back z)
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos mixCos_pos,abs_of_pos (by norm_num [delta] : 0 < delta)] at hh
  unfold rot
  unfold delta at hh ⊢
  linarith [C.back_le i z]

theorem diagonal_rotate (i : Fin 3) {x y : C2} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1-(1/100:ℝ)^2) * (‖C.M.sPart i x‖ * ‖C.M.sPart i y‖) ≤
      ‖C.rot i x‖ * ‖C.rot i y‖ +
      2/100 * (Gram.diagonal ‖C.privatePart i x‖ ‖C.privatePart i y‖).mass := by
  have he : mixCos^2 = 1-(1/100:ℝ)^2 := by
    have hh := mixing_unit
    unfold delta at hh
    linarith
  rw [← he,pow_two,mul_mul_mul_comm]
  have h₀ := mixCos_pos
  exact Gram.product_perturb
    ((mul_le_of_le_one_left (norm_nonneg (C.M.sPart i y)) mixCos_le).trans
      (((C.M.side i).norm_starProjection_apply_le _).trans_eq hy))
    (norm_nonneg _) ((C.rotation_le i _).trans_eq hx) (norm_nonneg _) (norm_nonneg _)
    (C.rotation_diff i x) (C.rotation_diff i y) (by positivity)

open Gram

def ProductEstimate : Prop := ∀ x y : C2,
  3/2 * ∑ i, ‖C.M.u (i,false) x‖ * ‖C.M.u (i,false) y‖ ≤
    ∑ i, ‖C.M.sPart i x‖ * ‖C.M.sPart i y‖

def SeparationEstimate : Prop := ∀ i j : Fin 3, i ≠ j → ∀ x : C2, x ∈ meanZero →
  ‖x‖^2 / 8 ≤ ‖C.Q i false x‖^2 + ‖C.Q j false x‖^2

def diagonalLoss (i : Fin 3) (x y : C2) :=
  ‖C.Q i false x‖ * ‖C.Q i false y‖ - ‖C.N i false x‖ * ‖C.N i false y‖ -
    ‖C.M.u (i,false) x‖ * ‖C.M.u (i,false) y‖

theorem diagonal_absorb (hr : C.ProductEstimate) (hp : C.SeparationEstimate)
    {x y : C2} (hx : x ∈ meanZero) (hy : y ∈ meanZero) (hx' : ‖x‖ = 1) (hy' : ‖y‖ = 1) :
    1/16 ≤ 5 * ∑ i, C.diagonalLoss i x y := by
  let R (i : Fin 3) := diagonal ‖C.rot i x‖ ‖C.rot i y‖
  let D (i : Fin 3) := diagonal ‖C.privatePart i x‖ ‖C.privatePart i y‖
  let S (i : Fin 3) := diagonal ‖C.M.sPart i x‖ ‖C.M.sPart i y‖
  let P (i : Fin 3) := diagonal ‖C.M.u (i,false) x‖ ‖C.M.u (i,false) y‖
  let H (i : Fin 3) := diagonal ‖C.Q i false x‖ ‖C.Q i false y‖
  have he : assembled R D = H := diagonal_assembled (fun i => C.Q_false_sq i x)
    (fun i => C.Q_false_sq i y)
  have hs : Pairwise fun i j => (H i).Separated (H j) := by
    intro i j h
    exact diagonal_sep (by simpa only [hx',one_pow] using hp i j h x hx)
      (by simpa only [hy',one_pow] using hp i j h y hy)
  have hl : 1/16 ≤ ∑ i, (assembled R D i).vol := by
    rw [he]
    simp only [H,diagonal_vol (norm_nonneg _) (norm_nonneg _)]
    exact diagonal_lower (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hs
  refine hl.trans (absorb R D S P (by rw [he]; exact hs) ?_ ?_ ?_)
  · simp only [S,P,diagonal_vol (norm_nonneg _) (norm_nonneg _)]
    exact hr x y
  · intro i
    simp only [S,R,diagonal_vol (norm_nonneg _) (norm_nonneg _)]
    exact C.diagonal_rotate i hx' hy'
  · rw [he,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [H,P,D,diagonal_vol (norm_nonneg _) (norm_nonneg _),diagonalLoss]
    linarith only [mul_le_mul (C.N_le i false x) (C.N_le i false y)
      (norm_nonneg _) (norm_nonneg _)]

end Construction
end OperatorPhaseRetrieval.Three

end

/-! Real Grams in an arbitrary complex Hilbert space, with the restriction
of scalars fixed explicitly even for spaces with other real instances. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def cGram (x y : E) := columns x y
def volumePair (x y : E) := area x y

theorem cGram_eval (x y : E) (a b : ℝ) :
    (cGram x y).eval a b = ‖(a:ℂ) • x + (b:ℂ) • y‖^2 := by
  rw [Complex.coe_smul,Complex.coe_smul]
  exact eval_columns x y a b

theorem volume_pos (x y : E) : 0 ≤ volumePair x y := (cGram x y).vol_nonneg
theorem volume_formula (x y : E) :
    volumePair x y = Real.sqrt (‖x‖^2 * ‖y‖^2 - (⟪x,y⟫_ℂ).re ^ 2) := rfl

theorem volume_change (x y : E) (a b c d : ℝ) :
    volumePair ((a:ℂ) • x + (b:ℂ) • y) ((c:ℂ) • x + (d:ℂ) • y) =
      |a*d-b*c| * volumePair x y := by
  simp only [Complex.coe_smul]
  exact area_change _ _ _ _ _ _

theorem volume_rotated (u v x y : E) {m : ℝ} (hu : ‖(mixCos:ℂ) • u - (delta:ℂ) • x‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ m) (hy : ‖y‖ ≤ m) :
    (1-(1/100 : ℝ)^2) * volumePair u v ≤
      volumePair ((mixCos:ℂ) • u - (delta:ℂ) • x) ((mixCos:ℂ) • v - (delta:ℂ) • y) + 2/100*m := by
  simp only [Complex.coe_smul] at hu ⊢
  have he : mixCos^2 = 1-(1/100:ℝ)^2 := by
    have hh := mixing_unit
    unfold delta at hh
    linarith
  exact rotated_area _ _ _ _ he hu
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos mixCos_pos]
        exact (mul_le_of_le_one_left (norm_nonneg _) mixCos_le).trans hv) hx hy

theorem gram_ext_eval {X Y : Gram} (h : ∀ a b, X.eval a b = Y.eval a b) : X = Y := by
  have ha : X.a = Y.a := by simpa [Gram.eval] using h 1 0
  have hb : X.b = Y.b := by simpa [Gram.eval] using h 0 1
  have hr : X.r = Y.r := by
    have hu := h 1 1
    unfold Gram.eval at hu
    linarith
  cases X; cases Y; congr

theorem dominates_volume {X Y : Gram} (h : ∀ a b, X.eval a b ≤ Y.eval a b) :
    X.vol ≤ Y.vol := by
  have he (a b : ℝ) : 0 ≤ (Y.a-X.a)*a^2 + 2*(Y.r-X.r)*a*b + (Y.b-X.b)*b^2 := by
    have hh := h a b
    unfold Gram.eval at hh
    linarith
  let Z : Gram := ⟨_,_,_,by simpa using he 1 0,by simpa using he 0 1,Gram.eval_psd he⟩
  have hz : Y = X.stack Z := by
    apply gram_ext_eval
    intro a b
    rw [Gram.eval_stack]
    simp only [Gram.eval,Z]
    ring
  rw [hz]
  exact (le_add_of_nonneg_right Z.vol_nonneg).trans (X.vol_stack Z)

theorem volume_le {x y : E} {u v : F}
    (h : ∀ a b : ℝ, ‖(a:ℂ) • x + (b:ℂ) • y‖ ≤ ‖(a:ℂ) • u + (b:ℂ) • v‖) :
    volumePair x y ≤ volumePair u v := by
  apply dominates_volume (X := cGram x y) (Y := cGram u v)
  intro a b
  rw [cGram_eval,cGram_eval]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a b) 2

end OperatorPhaseRetrieval.Three

end

/-! The quantitative determinant estimate on the actual measurement maps. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Construction
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (C : Construction)

def areaQ (x y : C2) := ∑ i, volumePair (C.Q i false x) (C.Q i false y)
def areaN (x y : C2) := ∑ i, volumePair (C.N i false x) (C.N i false y)
def areaU (x y : C2) := ∑ i, volumePair (C.M.u (i,false) x) (C.M.u (i,false) y)

theorem sign_area_le (x y : C2) (i : Fin 3) :
    volumePair (C.N i false x) (C.N i false y) ≤
      volumePair (C.privatePart i x) (C.privatePart i y) := by
  apply volume_le
  intro a b
  have hh := C.N_le i false ((a:ℂ) • x + (b:ℂ) • y)
  rwa [C.N_add,C.N_smul,C.N_smul,map_add,map_smul,map_smul] at hh

def rotL (i : Fin 3) :=
  (mixCos:ℂ) • C.M.sPart i - (delta:ℂ) • (C.routes i).swapIn.back

theorem rotL_apply (i : Fin 3) (z : C2) : C.rotL i z = C.rot i z := rfl

theorem signal_gram (x y : C2) :
    Gram.assembled (fun i => cGram (C.rot i x) (C.rot i y))
      (fun i => cGram (C.privatePart i x) (C.privatePart i y)) =
    fun i => cGram (C.Q i false x) (C.Q i false y) := by
  funext i
  apply gram_ext_eval
  intro a b
  have hh := C.Q_false_sq i ((a:ℂ) • x + (b:ℂ) • y)
  rw [← C.rotL_apply] at hh
  simp only [C.Q_add,C.Q_smul,map_add,map_smul] at hh
  simp only [Gram.assembled,Gram.eval_stack,cGram_eval,← add_assoc]
  exact hh.symm

theorem signal_separated {x y : C2} (hx : x ∈ meanZero) (hy : y ∈ meanZero)
    (hu : ‖x‖ = 1) (hv : ‖y‖ = 1) (ho : (⟪x,y⟫_ℂ).re = 0) :
    Pairwise fun i j => (cGram (C.Q i false x) (C.Q i false y)).Separated
      (cGram (C.Q j false x) (C.Q j false y)) := by
  intro i j h a b
  have he : ‖(a:ℂ) • x + (b:ℂ) • y‖^2 = a^2 + b^2 := by
    rw [← cGram_eval]
    change ‖x‖^2*a^2 + 2*(⟪x,y⟫_ℂ).re*a*b + ‖y‖^2*b^2 = _
    rw [hu,hv,ho]; ring
  have hh := C.Q_pair h _ (meanZero.add_mem (meanZero.smul_mem (a:ℂ) hx)
    (meanZero.smul_mem (b:ℂ) hy))
  rw [he] at hh
  simp only [C.Q_add,C.Q_smul] at hh
  rwa [cGram_eval,cGram_eval]

theorem signal_perturb (i : Fin 3) {x y : C2} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1-(1/100:ℝ)^2) * volumePair (C.M.sPart i x) (C.M.sPart i y) ≤
      volumePair (C.rot i x) (C.rot i y) +
      2/100*(cGram (C.privatePart i x) (C.privatePart i y)).mass := by
  let D := cGram (C.privatePart i x) (C.privatePart i y)
  have he : D.mass^2 = ‖C.privatePart i x‖^2 + ‖C.privatePart i y‖^2 := D.mass_sq
  have h₁ : ‖C.privatePart i x‖ ≤ D.mass :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm) D.mass_nonneg
  have h₂ : ‖C.privatePart i y‖ ≤ D.mass :=
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq he.symm) D.mass_nonneg
  exact volume_rotated (C.M.sPart i x) (C.M.sPart i y) ((C.routes i).swapIn.back x)
    ((C.routes i).swapIn.back y) ((C.rotation_le i x).trans_eq hx)
    (((C.M.side i).norm_starProjection_apply_le y).trans_eq hy)
    ((C.back_le i x).trans h₁) ((C.back_le i y).trans h₂)

theorem normalized_absorption {x y : C2} (hx : x ∈ meanZero) (hy : y ∈ meanZero)
    (hu : ‖x‖ = 1) (hv : ‖y‖ = 1) (ho : (⟪x,y⟫_ℂ).re = 0) :
    C.areaQ x y ≤ 5 * (C.areaQ x y - (C.areaN x y + C.areaU x y)) := by
  let R (i : Fin 3) := cGram (C.rot i x) (C.rot i y)
  let D (i : Fin 3) := cGram (C.privatePart i x) (C.privatePart i y)
  let S (i : Fin 3) := cGram (C.M.sPart i x) (C.M.sPart i y)
  let P (i : Fin 3) := cGram (C.M.u (i,false) x) (C.M.u (i,false) y)
  have he : Gram.assembled R D = _ := C.signal_gram x y
  have heq : C.areaQ x y = ∑ i, (Gram.assembled R D i).vol := by rw [he]; rfl
  have ht : C.areaN x y ≤ ∑ i, (D i).vol :=
    Finset.sum_le_sum (fun i _ => C.sign_area_le x y i)
  have hp : C.areaU x y = ∑ i, (P i).vol := rfl
  refine heq.trans_le (Gram.absorb R D S P ?_ ?_ (fun i => C.signal_perturb i hu hv) ?_)
  · rw [he]
    exact C.signal_separated hx hy hu hv ho
  · exact C.M.area_frame x y
  · linarith

end OperatorPhaseRetrieval.Three.Construction

end

/-! Removing the normalization from the area estimate by homogeneity,
including singular pairs. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem pair_triangular {x y : C2} (hx : x ∈ meanZero) (hy : y ∈ meanZero) :
    ∃ (u v : C2) (a b c : ℝ), x = (a:ℂ) • u ∧ y = (b:ℂ) • u + (c:ℂ) • v ∧
      u ∈ meanZero ∧ v ∈ meanZero ∧ (a*c ≠ 0 → ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (⟪u,v⟫_ℂ).re = 0) := by
  let t := (⟪x,y⟫_ℂ).re / ‖x‖^2
  let z := y - (t:ℂ) • x
  let u := unitVec x
  let v := unitVec z
  have he (r : C2) : (‖r‖ : ℂ) • unitVec r = r := by
    by_cases h : r = 0
    · simp [h]
    exact smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr h) _
  have hn (r : C2) (h : ‖r‖ ≠ 0) : ‖unitVec r‖ = 1 := by
    rw [unitVec,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (norm_nonneg _),inv_mul_cancel₀ h]
  refine ⟨u,v,‖x‖,t*‖x‖,‖z‖,(he x).symm,?_,meanZero.smul_mem _ hx,
    meanZero.smul_mem _ (meanZero.sub_mem hy (meanZero.smul_mem _ hx)),?_⟩
  · unfold u v
    rw [Complex.ofReal_mul,mul_smul,he,he]
    unfold z; abel
  · intro h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    refine ⟨hn _ ha,hn _ hb,?_⟩
    have ho : (⟪x,z⟫_ℂ).re = 0 := by
      unfold z
      rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,
        Complex.ofReal_re,zero_mul,sub_zero,← RCLike.re_to_complex (x := ⟪x,x⟫_ℂ),
        inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 ha)).symm
    unfold u v unitVec
    rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,← Complex.ofReal_inv,
      ← Complex.ofReal_inv]
    simp [ho]

theorem volume_triangular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : C2 →L[ℂ] E) (u v : C2) (a b c : ℝ) :
    volumePair (L ((a:ℂ) • u)) (L ((b:ℂ) • u + (c:ℂ) • v)) =
      |a*c| * volumePair (L u) (L v) := by
  rw [map_add,map_smul,map_smul,map_smul]
  simpa only [Complex.ofReal_zero,zero_smul,add_zero,zero_mul,sub_zero] using
    volume_change (L u) (L v) a 0 b c

namespace Construction
variable (C : Construction)

theorem absorption {x y : C2} (hx : x ∈ meanZero) (hy : y ∈ meanZero) :
    C.areaQ x y ≤ 5 * (C.areaQ x y - (C.areaN x y + C.areaU x y)) := by
  obtain ⟨u,v,a,b,c,rfl,rfl,hu,hv,hn⟩ := pair_triangular hx hy
  have he (L : Fin 3 → C2 →L[ℂ] C2) :
      ∑ i, volumePair (L i ((a:ℂ) • u)) (L i ((b:ℂ) • u + (c:ℂ) • v)) =
      |a*c| * ∑ i, volumePair (L i u) (L i v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => volume_triangular _ _ _ _ _ _
  have hq : C.areaQ ((a:ℂ) • u) ((b:ℂ) • u + (c:ℂ) • v) = |a*c| * C.areaQ u v :=
    he (fun i => C.QL i false)
  have he' : C.areaN ((a:ℂ) • u) ((b:ℂ) • u + (c:ℂ) • v) = |a*c| * C.areaN u v :=
    he (fun i => C.NL i false)
  have hp : C.areaU ((a:ℂ) • u) ((b:ℂ) • u + (c:ℂ) • v) = |a*c| * C.areaU u v := by
    unfold areaU
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => volume_triangular (C.M.take ((i,false),false)) u v a b c
  rw [hq,he',hp,← mul_add,← mul_sub,mul_left_comm (5:ℝ)]
  by_cases h : a*c = 0
  · simp [h]
  obtain ⟨h₁,h₂,h₃⟩ := hn h
  exact mul_le_mul_of_nonneg_left (C.normalized_absorption hu hv h₁ h₂ h₃) (abs_nonneg _)

end Construction
end OperatorPhaseRetrieval.Three

end

/-! Compact finite-dimensional representatives of a bounded list of columns.
The choice of representative need not be continuous. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace MatrixOrder ComplexOrder
open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]

theorem finite_coordinates (x : ι → E) :
    ∃ y : ι → EuclideanSpace ℂ ι, ∀ i j, ⟪x i,x j⟫_ℂ = ⟪y i,y j⟫_ℂ := by
  classical
  have hh := Matrix.posSemidef_gram ℂ x
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i), ?_⟩
  intro i j
  rw [← Matrix.gram_apply,hB]
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,
    PiLp.inner_apply,RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem finite_bounded_coordinates (x : ι → E) {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) :
    ∃ y ∈ Metric.closedBall (0 : ι → EuclideanSpace ℂ ι) M,
      ∀ i j, SamePair (x i) (x j) (y i) (y j) := by
  obtain ⟨y,hy⟩ := finite_coordinates x
  have he (i : ι) : ‖x i‖ = ‖y i‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (y i),hy]
  refine ⟨y,?_,fun i j => ⟨he i,he j,hy _ _⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hM]
  exact fun i => (he i).symm.trans_le (hx i)

theorem compact_coordinates (M : ℝ) :
    IsCompact (Metric.closedBall (0 : ι → EuclideanSpace ℂ ι) M) :=
  isCompact_closedBall _ _

end OperatorPhaseRetrieval.Three

end

/-! Compact two-column representatives at the common shell limit.
Both projections of the paired filter have the same limits, so the trace
supremum can be replaced by twice the area of the later pair. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace

theorem from_late {X : Type*} {l : Filter X} {f : Stage → X}
    (h : Tendsto (fun z : PairStage => f z.2) both l) : Tendsto f high l := by
  intro s hs
  have he : ∀ᶠ z : PairStage in iter shells high, f z.2 ∈ s := h hs
  obtain ⟨_,hh⟩ := (iter_eventually.mp he).exists
  exact hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def diagonalError (x y : Stage → E) (w : PairStage) :=
  dual (x w.2) (y w.2) (x (earlyIndex w)) (y (earlyIndex w)) -
    2 * volumePair (x w.2) (y w.2)

theorem diagonal_limit (x y : Stage → E) (hx : UnitBound x) (hy : UnitBound y) :
    Tendsto (diagonalError x y) both (𝓝 0) := by
  let f (z : Stage) (i : Bool) := if i then y z else x z
  have hb (z : Stage) (i : Bool) : ‖f z i‖ ≤ 1 := by cases i; exact hx z; exact hy z
  choose v hv hgram using fun z => finite_bounded_coordinates (f z) zero_le_one (hb z)
  have he (z : Stage) : SamePair (x z) (y z) (v z false) (v z true) := hgram z false true
  obtain ⟨u,_,hu⟩ := compact_limit (compact_coordinates (ι := Bool) 1) high v
    (Eventually.of_forall hv)
  have hc := tendsto_pi_nhds.mp hu
  have h₁ := dual_limit ((hc false).comp late_tendsto) ((hc true).comp late_tendsto)
    ((hc false).comp early_tendsto) ((hc true).comp early_tendsto)
  have h₂ := dual_limit ((hc false).comp late_tendsto) ((hc true).comp late_tendsto)
    ((hc false).comp late_tendsto) ((hc true).comp late_tendsto)
  have hh := h₁.sub h₂
  rw [sub_self] at hh
  refine hh.congr' (Eventually.of_forall fun z => ?_)
  have ha : dual (x z.2) (y z.2) (x z.2) (y z.2) =
      2 * volumePair (x z.2) (y z.2) := dual_self _ _
  exact congrArg₂ (· - ·) (dual_congr (he z.2) (he (earlyIndex z))).symm
    ((dual_congr (he z.2) (he z.2)).symm.trans ha)

namespace Batch
variable {C : Construction} (B : Batch C)

theorem x_unit : UnitBound B.x := fun _ => Window.norm_X _ _
theorem y_unit : UnitBound B.y := fun _ => Window.norm_Y _ _

theorem area_difference (h : B.Failing) (i : Fin 3) :
    ∃ e : PairStage → ℝ, Tendsto e both (𝓝 0) ∧ ∀ z : PairStage,
      volumePair (C.Q i false (B.x z.2)) (C.Q i false (B.y z.2)) ≤
      volumePair (C.N i false (B.x z.2)) (C.N i false (B.y z.2)) +
      volumePair (C.M.u (i,false) (B.x z.2)) (C.M.u (i,false) (B.y z.2)) + e z := by
  let Q := C.Q i false
  let N := C.N i false
  let P := C.M.u (i,false)
  have hQ := diagonal_limit (fun z => Q (B.x z)) (fun z => Q (B.y z))
    (fun z => (C.Q_norm _ _ _).trans (B.x_unit z)) (fun z => (C.Q_norm _ _ _).trans (B.y_unit z))
  have hN := diagonal_limit (fun z => N (B.x z)) (fun z => N (B.y z))
    (fun z => (C.N_norm _ _ _).trans (B.x_unit z)) (fun z => (C.N_norm _ _ _).trans (B.y_unit z))
  have hP := diagonal_limit (fun z => P (B.x z)) (fun z => P (B.y z))
    (fun z => (C.M.take_norm _ _).trans (B.x_unit z))
    (fun z => (C.M.take_norm _ _).trans (B.y_unit z))
  obtain ⟨e,he,hb⟩ := (B.compare_self h).trace B.localX B.localY i false
  have hh := (((hN.add hP).add he).sub hQ).div_const 2
  simp only [add_zero,sub_zero,zero_div] at hh
  refine ⟨_,hh,fun z => ?_⟩
  have hu := hb z
  unfold Construction.competitor at hu
  dsimp only [diagonalError,P,Q,N]
  linarith only [hu]

end Batch
end OperatorPhaseRetrieval.Three

end
