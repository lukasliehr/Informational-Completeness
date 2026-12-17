import OperatorPhaseRetrieval.Three.RankOne

/-! Vanishing real areas of the three positive projections select three
real rows. Their kernels are distinct by the two-setting lower bound. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {B : Batch C}

theorem rank_nonzero (hB : B.Failing)
    (hf : ∀ k, ‖(B.D k).f‖ = 1) (hg : ∀ k, ‖(B.D k).g‖ = 1)
    (ho : ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0)
    (q : ℝ × ℝ) (hq : q ≠ 0) :
    ¬ Tendsto (fun z => ‖combination q (B.x z) (B.y z)‖) high (𝓝 0) := by
  intro hz
  let r := Real.sqrt (q.2^2 + q.1^2)
  have he : r^2 = q.2^2 + q.1^2 := Real.sq_sqrt (by positivity)
  have hr : r ≠ 0 := by
    intro h
    rw [h] at he
    exact hq (Prod.ext (by change q.1 = 0; nlinarith [sq_nonneg q.2])
      (by change q.2 = 0; nlinarith [sq_nonneg q.1]))
  apply rank_one_impossible hB hf hg ho (r⁻¹*q.2) (r⁻¹*(-q.1))
  · rw [mul_pow,mul_pow,neg_sq,← mul_add,← he,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr)]
  · have ht := hz.const_mul ‖((r⁻¹:ℝ):ℂ)‖
    rw [mul_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall fun z => by
      dsimp only [combination]
      rw [← norm_smul,smul_sub,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg,
        mul_smul,mul_smul,neg_smul,smul_neg,sub_eq_add_neg]

namespace ROne

theorem limit_row (u v : Stage → C2) (hu : UnitBound u) (hv : UnitBound v)
    (hvol : Tendsto (fun z => volumePair (u z) (v z)) high (𝓝 0)) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ Tendsto (fun z => ‖combination p (u z) (v z)‖) high (𝓝 0) := by
  obtain ⟨a,_,ha⟩ := real_limit (u := high) (f := fun z => ‖u z‖)
    (Eventually.of_forall fun z => And.intro (norm_nonneg _) (hu z))
  obtain ⟨b,_,hb⟩ := real_limit (u := high) (f := fun z => ‖v z‖)
    (Eventually.of_forall fun z => And.intro (norm_nonneg _) (hv z))
  have hrb (z : Stage) : |(⟪u z,v z⟫_ℂ).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_one₀ (hu z) (norm_nonneg _) (hv z)))
  obtain ⟨r,_,hr⟩ := real_limit (u := high) (f := fun z => (⟪u z,v z⟫_ℂ).re)
    (Eventually.of_forall fun z => abs_le.mp (hrb z))
  have hd : a^2*b^2-r^2 = 0 := by
    apply tendsto_nhds_unique (((ha.pow 2).mul (hb.pow 2)).sub (hr.pow 2))
    have ht := hvol.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    exact ht.congr' (Eventually.of_forall fun z => (cGram (u z) (v z)).vol_sq)
  let g : Gram := ⟨a^2,b^2,r,sq_nonneg _,sq_nonneg _,hd.ge⟩
  have he : g.vol = 0 := by
    change Real.sqrt (a^2*b^2-r^2) = 0
    rw [hd,Real.sqrt_zero]
  obtain ⟨p,hp,h⟩ := Gram.direction he
  refine ⟨p,hp,?_⟩
  have ht : Tendsto (fun z => (cGram (u z) (v z)).eval p.2 (-p.1)) high
      (𝓝 (g.eval p.2 (-p.1))) :=
    (((ha.pow 2).mul_const (p.2^2)).add (((hr.const_mul 2).mul_const p.2).mul_const
      (-p.1))).add ((hb.pow 2).mul_const ((-p.1)^2))
  rw [show g.eval p.2 (-p.1) = 0 from h] at ht
  simpa only [cGram_eval,Complex.ofReal_neg,neg_smul,← sub_eq_add_neg,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,combination] using ht.sqrt

theorem row_scale (u v : Stage → C2) (p : ℝ × ℝ) (c : ℝ)
    (h : Tendsto (fun z => ‖combination p (u z) (v z)‖) high (𝓝 0)) :
    Tendsto (fun z => ‖combination (c • p) (u z) (v z)‖) high (𝓝 0) := by
  have ht := h.const_mul ‖(c:ℂ)‖
  rw [mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun z => by
    simp only [combination,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,
      mul_smul,← smul_sub,norm_smul]

theorem common_row {p q : ℝ × ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hd : detRow p q = 0) :
    ∃ a b : ℝ, a • p = b • q ∧ b • q ≠ 0 := by
  unfold detRow at hd
  by_cases he : p.1 = 0
  · have h : p.2 ≠ 0 := fun h' => hp (Prod.ext he h')
    exact ⟨q.2,p.2,by ext <;> simp <;> linarith,smul_ne_zero h hq⟩
  · exact ⟨q.1,p.1,by ext <;> simp <;> linarith,smul_ne_zero he hq⟩

theorem common_zero {i j : Fin 3} (h : i ≠ j) (p : ℝ × ℝ)
    (hi : Tendsto (fun z => ‖C.Q i false (combination p (B.x z) (B.y z))‖) high (𝓝 0))
    (hj : Tendsto (fun z => ‖C.Q j false (combination p (B.x z) (B.y z))‖) high (𝓝 0)) :
    Tendsto (fun z => ‖combination p (B.x z) (B.y z)‖) high (𝓝 0) := by
  have ht := ((hi.pow 2).add (hj.pow 2)).const_mul 8
  norm_num at ht
  have hh : Tendsto (fun z => ‖combination p (B.x z) (B.y z)‖^2) high (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ ht
    intro z
    have hm : combination p (B.x z) (B.y z) ∈ meanZero :=
      meanZero.sub_mem (meanZero.smul_mem _ (B.x_centered z)) (meanZero.smul_mem _ (B.y_centered z))
    linarith only [C.Q_pair h _ hm]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

end ROne

theorem directions_of_vanishing (hB : B.Failing)
    (hf : ∀ k, ‖(B.D k).f‖ = 1) (hg : ∀ k, ‖(B.D k).g‖ = 1)
    (ho : ∀ k, (⟪(B.D k).f,(B.D k).g⟫_ℂ).re = 0)
    (hvol : ∀ i, Tendsto (fun z => volumePair (C.Q i false (B.x z)) (C.Q i false (B.y z)))
      high (𝓝 0)) :
    ∃ q : Fin 3 → ℝ × ℝ, (∀ i, q i ≠ 0) ∧ (Pairwise fun i j => detRow (q i) (q j) ≠ 0) ∧
      ∀ i, Tendsto (fun z => ‖C.Q i false (combination (q i) (B.x z) (B.y z))‖) high (𝓝 0) := by
  let u := fun i z => C.Q i false (B.x z)
  let v := fun i z => C.Q i false (B.y z)
  have hu (i : Fin 3) : UnitBound (u i) :=
    fun z => (C.Q_norm _ _ _).trans ((B.D z.2).norm_X _)
  have hv (i : Fin 3) : UnitBound (v i) :=
    fun z => (C.Q_norm _ _ _).trans ((B.D z.2).norm_Y _)
  choose q hq h using fun i => ROne.limit_row (u i) (v i) (hu i) (hv i) (hvol i)
  have he (i : Fin 3) (z : Stage) (p : ℝ × ℝ) :
      C.Q i false (combination p (B.x z) (B.y z)) = combination p (u i z) (v i z) := by
    change C.QL i false _ = combination p (C.QL i false _) (C.QL i false _)
    rw [combination,map_sub,map_smul,map_smul]; rfl
  refine ⟨q,hq,?_,fun i => by simp only [he]; exact h i⟩
  intro i j hij hd
  obtain ⟨a,b,hab,hne⟩ := ROne.common_row (hq i) (hq j) hd
  apply rank_nonzero hB hf hg ho _ hne
  apply ROne.common_zero hij
  · simp only [he,← hab]
    exact ROne.row_scale (u i) (v i) _ _ (h i)
  · simp only [he]
    exact ROne.row_scale (u j) (v j) _ _ (h j)

end OperatorPhaseRetrieval.Three

end

/-! The three limiting row equations give a common complex factor for group one.
Work in the vector space of sequences modulo sequences converging to zero. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace PhaseRows
section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem factor {p : ℝ × ℝ} (hp : p ≠ 0) {v w : E} (hv : crossRow p v w = 0) :
    ∃ u : E, v = (p.1:ℂ) • u ∧ w = (p.2:ℂ) • u := by
  rw [crossRow,sub_eq_zero] at hv
  by_cases he : (p.1:ℂ) = 0
  · have hn : (p.2:ℂ) ≠ 0 := by
      intro h
      exact hp (Prod.ext (Complex.ofReal_eq_zero.mp he) (Complex.ofReal_eq_zero.mp h))
    refine ⟨(p.2:ℂ)⁻¹ • w,?_,(smul_inv_smul₀ hn w).symm⟩
    rw [he,zero_smul] at hv ⊢
    exact (smul_eq_zero.mp hv).resolve_left hn
  · refine ⟨(p.1:ℂ)⁻¹ • v,(smul_inv_smul₀ he v).symm,?_⟩
    rw [smul_comm,hv,inv_smul_smul₀ he]

theorem phase {p q r : ℝ × ℝ} (hp : p ≠ 0)
    (hpq : detRow p q ≠ 0) (hpr : detRow p r ≠ 0) (hqr : detRow q r ≠ 0)
    (x y v w : E)
    (hv : crossRow p v w = 0)
    (hq : crossRow q (pairedMate (alpha true) beta x v) (pairedMate (alpha true) beta y w) = 0)
    (hr : crossRow r (pairedMate (star (alpha true)) (-beta) x v)
      (pairedMate (star (alpha true)) (-beta) y w) = 0) :
    ∃ (u : E) (z t : ℂ), x = z • u ∧ y = t • u ∧
      z * Complex.I * star t - t * Complex.I * star z ≠ 0 := by
  let d : ℝ := 1 / (Real.sqrt 2 * Real.sqrt 3)
  have hd : d ≠ 0 := by unfold d; positivity
  obtain ⟨u,rfl,rfl⟩ := factor hp hv
  have hb : beta ≠ 0 := by unfold beta; exact div_ne_zero (by simp) (by norm_num)
  have h₁ := crossRow_eq (p := p) (q := q) x y u (-star beta) (star (alpha true))
    (by simpa using hb) hq
  have h₂ := crossRow_eq (p := p) (q := r) x y u (-star (-beta)) (star (star (alpha true)))
    (by simpa using hb) hr
  have he : -star (alpha true) / -star beta = (d:ℂ) * (1-Complex.I) := by
    simp [alpha,beta,d]
    ring
  have hf : -star (star (alpha true)) / -star (-beta) = -(d:ℂ) * (1+Complex.I) := by
    simp [alpha,beta,d]
    ring
  rw [he] at h₁
  rw [hf] at h₂
  exact ⟨u,phase_factor hd hpq hpr hqr h₁ h₂⟩

end

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

def null : Submodule ℂ (Stage → E) where
  carrier := {f | Tendsto f high (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} (hx : Tendsto x high (𝓝 0)) (hy : Tendsto y high (𝓝 0)) := by
    change Tendsto (fun z => x z + y z) high (𝓝 0)
    simpa only [zero_add] using hx.add hy
  smul_mem' a x (hx : Tendsto x high (𝓝 0)) := by
    change Tendsto (fun z => a • x z) high (𝓝 0)
    simpa only [smul_zero] using hx.const_smul a

variable {E}

theorem null_iff (x : Stage → E) :
    (null E).mkQ x = 0 ↔ Tendsto (fun z => ‖x z‖) high (𝓝 0) := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact tendsto_zero_iff_norm_tendsto_zero

theorem near_of_mkQ {x w : Stage → E} {a : ℂ}
    (h : (null E).mkQ x = a • (null E).mkQ w) :
    Tendsto (fun z => ‖x z - a • w z‖) high (𝓝 0) := by
  apply (null_iff (x - a • w)).mp
  rw [map_sub,map_smul,h,sub_self]

theorem cross_mkQ {x y : Stage → E} {p : ℝ × ℝ}
    (h : Tendsto (fun z => ‖crossRow p (x z) (y z)‖) high (𝓝 0)) :
    crossRow p ((null E).mkQ x) ((null E).mkQ y) = 0 := by
  have hh := (null_iff (crossRow p x y)).mpr h
  simpa only [crossRow,map_sub,map_smul] using hh

theorem mate_mkQ {x y v w : Stage → E} {p : ℝ × ℝ} {a b : ℂ}
    (h : Tendsto (fun z => ‖crossRow p (pairedMate a b (x z) (v z))
      (pairedMate a b (y z) (w z))‖) high (𝓝 0)) :
    crossRow p (pairedMate a b ((null E).mkQ x) ((null E).mkQ v))
      (pairedMate a b ((null E).mkQ y) ((null E).mkQ w)) = 0 := by
  have hh := cross_mkQ (x := pairedMate a b x v) (y := pairedMate a b y w) (p := p) h
  simpa only [pairedMate,map_add,map_smul] using hh

end
theorem of_limits {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : Fin 3 → ℝ × ℝ) (hq : ∀ i, q i ≠ 0)
    (hd : Pairwise fun i j => detRow (q i) (q j) ≠ 0)
    (i : Fin 3) (x y v w : Stage → E)
    (he : ∀ j, Tendsto (fun z => ‖crossRow (q j)
      (selectMate j (i,true) (x z) (v z)) (selectMate j (i,true) (y z) (w z))‖) high (𝓝 0)) :
    ∃ (a b : ℂ) (s : Stage → E), a * Complex.I * star b - b * Complex.I * star a ≠ 0 ∧
      Tendsto (fun z => ‖x z - a • s z‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖y z - b • s z‖) high (𝓝 0) := by
  have h₀ := he i
  have h₁ := he (i+1)
  have h₂ := he (i+2)
  simp only [mate_self (i,true)] at h₀
  simp only [mate_next (i,true)] at h₁
  simp only [mate_last (i,true)] at h₂
  have hi := (by decide : ∀ i : Fin 3, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2) i
  let P := (null E).mkQ
  obtain ⟨u,a,b,ha,hb,hab⟩ := phase (hq i) (hd hi.1) (hd hi.2.1) (hd hi.2.2)
    (P x) (P y) (P v) (P w) (cross_mkQ (x := v) (y := w) h₀)
    (mate_mkQ (x := x) (y := y) (v := v) (w := w) h₁) (mate_mkQ (x := x) (y := y) (v := v) (w := w) h₂)
  obtain ⟨s,rfl⟩ := (null E).mkQ_surjective u
  exact ⟨a,b,s,hab,near_of_mkQ ha,near_of_mkQ hb⟩
end PhaseRows

theorem Model.Srow_combination (M : Model) (j : Fin 3) (g : GroupIndex)
    (q : ℝ × ℝ) (x y : C2) :
    M.Srow j g (combination q x y) =
      crossRow q (selectMate j g (M.u g x) (M.v g x)) (selectMate j g (M.u g y) (M.v g y)) := by
  simp only [Srow,combination,crossRow,selectMate,pairedMate,u,v,map_sub,map_smul]
  module

theorem Model.Srow_small (M : Model) (j : Fin 3) (g : GroupIndex) (q : ℝ × ℝ)
    (x y : Stage → C2)
    (h : Tendsto (fun z => ‖M.sPart j (combination q (x z) (y z))‖) high (𝓝 0)) :
    Tendsto (fun z => ‖crossRow q
      (selectMate j g (M.u g (x z)) (M.v g (x z)))
      (selectMate j g (M.u g (y z)) (M.v g (y z)))‖) high (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro z
  rw [← M.Srow_combination]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [M.side_energy]
  exact Finset.single_le_sum (f := fun g => ‖M.Srow j g (combination q (x z) (y z))‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem phase_from_rows {C : Construction} {B : Batch C}
    (q : Fin 3 → ℝ × ℝ) (hq : ∀ i, q i ≠ 0)
    (hd : Pairwise fun i j => detRow (q i) (q j) ≠ 0)
    (h : ∀ i, Tendsto (fun z => ‖C.M.sPart i (combination (q i) (B.x z) (B.y z))‖) high (𝓝 0))
    (i : Fin 3) :
    ∃ (a b : ℂ) (w : Stage → C.M.data), a * Complex.I * star b - b * Complex.I * star a ≠ 0 ∧
      Tendsto (fun z => ‖C.M.u (i,true) (B.x z) - a • w z‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.M.u (i,true) (B.y z) - b • w z‖) high (𝓝 0) := by
  let x z := C.M.u (i,true) (B.x z)
  let y z := C.M.u (i,true) (B.y z)
  let v z := C.M.v (i,true) (B.x z)
  let w z := C.M.v (i,true) (B.y z)
  have he (j) := C.M.Srow_small j (i,true) (q j) B.x B.y (h j)
  exact PhaseRows.of_limits q hq hd i x y v w he

end OperatorPhaseRetrieval.Three

end

/-! Each private block appears in two other settings. Their independent
vanishing combinations force both private columns to tend to zero. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
local notation "C2" => Lp ℂ 2 normalProduct

namespace Construction
variable (C : Construction)

theorem private_le_other_Q {i j : Fin 3} (h : i ≠ j) (z : C2) :
    ‖C.privatePart i z‖ ≤ ‖C.Q j false z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [C.Q_false_sq]
  rcases three_cases i j with he | rfl | rfl
  · exact (h he).elim
  · linarith only [sq_nonneg ‖C.rot j z‖,sq_nonneg ‖C.privatePart (j+2) z‖]
  · exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem side_le_Q_private (i : Fin 3) (z : C2) :
    ‖C.M.sPart i z‖ ≤ 2 * (‖C.Q i false z‖ + ‖C.privatePart i z‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [C.Q_lower i z,sq_nonneg ‖C.M.base.starProjection z‖,
    sq_nonneg ‖C.privatePart i z‖,sq_nonneg ‖C.Q i false z‖,
    mul_nonneg (norm_nonneg (C.Q i false z)) (norm_nonneg (C.privatePart i z))]

end Construction

namespace PhaseRows
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem pair_zero {p q : ℝ × ℝ} (hd : detRow p q ≠ 0) {x y : Stage → E}
    (hp : Tendsto (fun z => ‖crossRow p (x z) (y z)‖) high (𝓝 0))
    (hq : Tendsto (fun z => ‖crossRow q (x z) (y z)‖) high (𝓝 0)) :
    Tendsto (fun z => ‖x z‖) high (𝓝 0) ∧ Tendsto (fun z => ‖y z‖) high (𝓝 0) ∧
      ∀ r, Tendsto (fun z => ‖crossRow r (x z) (y z)‖) high (𝓝 0) := by
  have ha := cross_mkQ (x := x) (y := y) hp
  have hb := cross_mkQ (x := x) (y := y) hq
  have hz (r : ℝ × ℝ) : crossRow r ((null E).mkQ x) ((null E).mkQ y) =
      crossRow r 0 0 ↔ crossRow r ((null E).mkQ x) ((null E).mkQ y) = 0 := by
    simp [crossRow]
  obtain ⟨hx,hy⟩ := row_unique hd ((hz p).mpr ha) ((hz q).mpr hb)
  refine ⟨(null_iff x).mp hx,(null_iff y).mp hy,fun r => ?_⟩
  apply (null_iff (crossRow r x y)).mp
  simp only [crossRow,map_sub,map_smul,hx,hy,smul_zero,sub_zero]

end PhaseRows

theorem private_of_directions {C : Construction} {B : Batch C}
    (q : Fin 3 → ℝ × ℝ) (hd : Pairwise fun i j => detRow (q i) (q j) ≠ 0)
    (h : ∀ i, Tendsto (fun z => ‖C.Q i false (combination (q i) (B.x z) (B.y z))‖) high (𝓝 0)) :
    ∀ i, Tendsto (fun z => ‖C.privatePart i (B.x z)‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.privatePart i (B.y z)‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.M.sPart i (combination (q i) (B.x z) (B.y z))‖) high (𝓝 0) := by
  intro i
  let x z := C.privatePart i (B.x z)
  let y z := C.privatePart i (B.y z)
  have he (r : ℝ × ℝ) (z : Stage) :
      crossRow r (x z) (y z) = C.privatePart i (combination r (B.x z) (B.y z)) := by
    rw [combination,map_sub,map_smul,map_smul]
    rfl
  have ho (j : Fin 3) (hij : i ≠ j) :
      Tendsto (fun z => ‖crossRow (q j) (x z) (y z)‖) high (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) _ (h j)
    intro z
    rw [he]
    exact C.private_le_other_Q hij _
  have hi := (by decide : ∀ i : Fin 3, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2) i
  obtain ⟨hx,hy,hxy⟩ := PhaseRows.pair_zero (x := x) (y := y) (hd hi.2.2)
    (ho _ hi.1) (ho _ hi.2.1)
  refine ⟨hx,hy,?_⟩
  have hh := ((h i).add (hxy (q i))).const_mul 2
  rw [zero_add,mul_zero] at hh
  apply squeeze_zero (fun _ => norm_nonneg _) _ hh
  intro z
  rw [he]
  exact C.side_le_Q_private _ _

end OperatorPhaseRetrieval.Three

end

/-! A nonvanishing side row yields a nonvanishing copy in the second
positive group when both private components tend to zero. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct

namespace ROne

theorem side_factor {S : Submodule ℂ C2} (q : ℝ × ℝ) (hq : q ≠ 0)
    (u v : Stage → C2) (hu : ∀ z, u z ∈ S) (hv : ∀ z, v z ∈ S)
    (h₁ : ∀ z, ‖u z‖ ≤ 1) (h₂ : ∀ z, ‖v z‖ ≤ 1)
    (h : Tendsto (fun z => ‖combination q (u z) (v z)‖) high (𝓝 0)) :
    ∃ (e : Stage → C2) (K : ℝ), (∀ z, e z ∈ S) ∧ (∀ z, ‖e z‖ ≤ K) ∧
      Tendsto (fun z => ‖u z - (q.1:ℂ) • e z‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖v z - (q.2:ℂ) • e z‖) high (𝓝 0) := by
  by_cases ha : (q.1:ℂ) = 0
  · have hb : (q.2:ℂ) ≠ 0 := by
      intro hb
      exact hq (Prod.ext (Complex.ofReal_eq_zero.mp ha) (Complex.ofReal_eq_zero.mp hb))
    refine ⟨fun z => (q.2:ℂ)⁻¹ • v z,‖(q.2:ℂ)⁻¹‖,fun z => S.smul_mem _ (hv z),?_,?_,?_⟩
    · intro z
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h₂ z)
    · have ht := h.const_mul ‖(q.2:ℂ)⁻¹‖
      rw [mul_zero] at ht
      apply ht.congr'
      exact Eventually.of_forall fun z => by
        dsimp only [combination]
        rw [ha,zero_smul,zero_smul,sub_zero,sub_zero,← norm_smul,inv_smul_smul₀ hb]
    · simp [smul_inv_smul₀ hb]
  · refine ⟨fun z => (q.1:ℂ)⁻¹ • u z,‖(q.1:ℂ)⁻¹‖,fun z => S.smul_mem _ (hu z),?_,?_,?_⟩
    · intro z
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h₁ z)
    · simp [smul_inv_smul₀ ha]
    · have ht := h.const_mul ‖(q.1:ℂ)⁻¹‖
      rw [mul_zero] at ht
      apply ht.congr'
      exact Eventually.of_forall fun z => by
        dsimp only [combination]
        rw [← norm_smul,smul_sub,inv_smul_smul₀ ha,smul_comm _ (q.2:ℂ),norm_sub_rev]

theorem side_zero {e x : Stage → C2} {c : ℂ}
    (he : Tendsto (fun z => ‖e z‖) high (𝓝 0))
    (hx : Tendsto (fun z => ‖x z - c • e z‖) high (𝓝 0)) :
    Tendsto (fun z => ‖x z‖) high (𝓝 0) := by
  have ht := hx.add (he.const_mul ‖c‖)
  rw [mul_zero,add_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  rw [← norm_smul]
  exact norm_le_norm_sub_add _ _

theorem lift_side (C : Construction) (i : Fin 3) {e x : Stage → C2} {a : ℂ}
    (hp : Tendsto (fun z => ‖C.privatePart i (x z)‖) high (𝓝 0))
    (hx : Tendsto (fun z => ‖C.M.sPart i (x z) - a • e z‖) high (𝓝 0)) :
    Tendsto (fun z => ‖C.Q i true (x z) - a • ((delta:ℂ) • (C.routes i).J.map (e z))‖)
      high (𝓝 0) := by
  have ht := (hp.const_mul 3).add (hx.const_mul ‖(delta:ℂ)‖)
  rw [mul_zero,mul_zero,add_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((delta:ℂ) • (C.routes i).J.map (x z)) _).trans
    (add_le_add (C.Q_true_le _ _) ?_)
  rw [smul_comm a (delta:ℂ),← smul_sub,norm_smul]
  have he : (C.routes i).J.map (C.M.sPart i (x z)) = (C.routes i).J.map (x z) :=
    (C.routes i).J.ignore _
  have hb := (C.routes i).J.norm_le (C.M.sPart i (x z) - a • e z)
  rw [map_sub,map_smul,he] at hb
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end ROne

theorem positive_copy_of_row {C : Construction} {B : Batch C} (i : Fin 3) (q : ℝ × ℝ) (hq : q ≠ 0)
    (h₁ : Tendsto (fun z => ‖C.privatePart i (B.x z)‖) high (𝓝 0))
    (h₂ : Tendsto (fun z => ‖C.privatePart i (B.y z)‖) high (𝓝 0))
    (h₃ : Tendsto (fun z => ‖C.M.sPart i (combination q (B.x z) (B.y z))‖) high (𝓝 0))
    (hne : ¬ (Tendsto (fun z => ‖C.M.sPart i (B.x z)‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.M.sPart i (B.y z)‖) high (𝓝 0))) :
    ∃ d : Stage → C2, ∃ l : ℝ, 0 < l ∧ (∀ z, d z ∈ C.M.positive true) ∧
      Tendsto (fun z => ‖d z‖) high (𝓝 l) ∧
      Tendsto (fun z => ‖C.Q i true (B.x z) - (q.1:ℂ) • d z‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.Q i true (B.y z) - (q.2:ℂ) • d z‖) high (𝓝 0) := by
  have hs : Tendsto (fun z => ‖combination q (C.M.sPart i (B.x z)) (C.M.sPart i (B.y z))‖)
      high (𝓝 0) := by simpa only [combination,map_sub,map_smul] using h₃
  obtain ⟨e,K,he,hK,hx,hy⟩ := ROne.side_factor q hq (fun z => C.M.sPart i (B.x z))
    (fun z => C.M.sPart i (B.y z)) (fun _ => C.M.sPart_mem i _) (fun _ => C.M.sPart_mem i _)
    (fun z => ((C.M.side i).norm_starProjection_apply_le _).trans ((B.D z.2).norm_X _))
    (fun z => ((C.M.side i).norm_starProjection_apply_le _).trans ((B.D z.2).norm_Y _)) hs
  obtain ⟨l,hl,ht⟩ := real_limit (u := high) (f := fun z => ‖e z‖)
    (Eventually.of_forall fun z => And.intro (norm_nonneg _) (hK z))
  have hp : 0 < l := by
    rcases hl.1.eq_or_lt with h|h
    · subst l
      exact (hne ⟨ROne.side_zero ht hx,ROne.side_zero ht hy⟩).elim
    · exact h
  refine ⟨fun z => (delta:ℂ) • (C.routes i).J.map (e z),‖(delta:ℂ)‖ * l,
    mul_pos (norm_pos_iff.mpr (by norm_num [delta])) hp,
    fun z => (C.M.positive true).smul_mem _ ((C.routes i).J.mem _),?_,
    ROne.lift_side C i h₁ hx,ROne.lift_side C i h₂ hy⟩
  apply (ht.const_mul ‖(delta:ℂ)‖).congr'
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [norm_smul,(C.routes i).J.norm_eq _ (he z)]

end OperatorPhaseRetrieval.Three

end

/-! If one entire side projection vanished, pairing it with a second
setting would give a real null direction for the full input. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem side_nonzero {C : Construction} {B : Batch C}
    (q : Fin 3 → ℝ × ℝ) (hq : ∀ i, q i ≠ 0)
    (_hd : Pairwise fun i j => detRow (q i) (q j) ≠ 0)
    (hs : ∀ i, Tendsto (fun z => ‖C.M.sPart i (combination (q i) (B.x z) (B.y z))‖)
      high (𝓝 0))
    (hp₁ : ∀ i, Tendsto (fun z => ‖C.privatePart i (B.x z)‖) high (𝓝 0))
    (hp₂ : ∀ i, Tendsto (fun z => ‖C.privatePart i (B.y z)‖) high (𝓝 0))
    (hr : ∀ p : ℝ × ℝ, p ≠ 0 →
      ¬ Tendsto (fun z => ‖combination p (B.x z) (B.y z)‖) high (𝓝 0))
    (i : Fin 3) : ¬ (Tendsto (fun z => ‖C.M.sPart i (B.x z)‖) high (𝓝 0) ∧
      Tendsto (fun z => ‖C.M.sPart i (B.y z)‖) high (𝓝 0)) := by
  rintro ⟨hx,hy⟩
  let j := i+1
  have hij : i ≠ j := (by decide : ∀ k : Fin 3, k ≠ k+1) i
  let u := fun z => combination (q j) (B.x z) (B.y z)
  have hc (z) : u z ∈ meanZero :=
    meanZero.sub_mem (meanZero.smul_mem _ (B.x_centered z)) (meanZero.smul_mem _ (B.y_centered z))
  have hm (L : C2 →L[ℂ] C2)
      (h₁ : Tendsto (fun z => ‖L (B.x z)‖) high (𝓝 0))
      (h₂ : Tendsto (fun z => ‖L (B.y z)‖) high (𝓝 0)) :
      Tendsto (fun z => ‖L (u z)‖) high (𝓝 0) := by
    have ht := (h₁.const_mul ‖((q j).2:ℂ)‖).add (h₂.const_mul ‖((q j).1:ℂ)‖)
    rw [mul_zero,mul_zero,add_zero] at ht
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro z
    dsimp only [u,combination]
    rw [map_sub,map_smul,map_smul,← norm_smul,← norm_smul]
    exact norm_sub_le _ _
  have hp (k) : Tendsto (fun z => ‖C.personal k (u z)‖) high (𝓝 0) := by
    apply (hm (C.privatePart k) (hp₁ k) (hp₂ k)).congr'
    exact Eventually.of_forall fun z => by
      change ‖C.privatePart k (u z)‖ = ‖constantPart (u z) + C.privatePart k (u z)‖
      have hh : ⟪vacuum,u z⟫_ℂ = 0 := hc z
      rw [constantPart_apply,hh,zero_smul,zero_add]
  have h₀ : Tendsto (fun z => ‖C.M.primary (u z)‖) high (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun z => C.primary_le _)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hp k)
  have hi := hm (C.M.sPart i) hx hy
  have hj : Tendsto (fun z => ‖C.M.sPart j (u z)‖) high (𝓝 0) := hs j
  have ht := (((h₀.pow 2).add (((hi.pow 2).add (hj.pow 2)).const_mul 5))).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero,Real.sqrt_zero] at ht
  apply hr (q j) (hq j)
  change Tendsto (fun z => ‖u z‖) high (𝓝 0)
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  apply Real.le_sqrt_of_sq_le
  linarith only [C.M.double_frame hij (u z)]

end OperatorPhaseRetrieval.Three

end
