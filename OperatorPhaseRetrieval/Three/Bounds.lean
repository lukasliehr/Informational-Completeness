import OperatorPhaseRetrieval.Three.Duality

/-! Projection of the realized unitary onto the three deterministic output
groups. The component orthogonal to the terminal space does not contribute. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace Construction
variable (C : Construction) (i : Fin 3)

theorem target_residual (z : C2) :
    C.U i z - (C.routes i).wired.map z ∈ (C.M.target i)ᗮ := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (C.routes i).wired_onto y hy
  have he : C.U i x = (C.routes i).wired.map x := by
    have hz : ⟪vacuum,x⟫_ℂ = 0 := hx.2
    rw [C.seed _ _ hx.1,Slice.plus_apply,constantPart_apply,hz,zero_smul,zero_add]
  rw [inner_sub_right,(C.routes i).wired.gram _ hx,← he,(C.U i).inner_map_map,sub_self]

theorem target_project {S : Submodule ℂ C2} [S.HasOrthogonalProjection]
    (hs : S ≤ C.M.target i) (z : C2) :
    S.starProjection (C.U i z) = S.starProjection ((C.routes i).wired.map z) := by
  have hh := S.starProjection_apply_eq_zero_iff.mpr
    (Submodule.orthogonal_le hs (C.target_residual i z))
  rwa [map_sub,sub_eq_zero] at hh

theorem Q_false (z : C2) : C.Q i false z = (C.routes i).G.map ((C.routes i).mix z) := by
  rw [Q,Model.plus,C.target_project i (C.M.positive_le i false),Model.Wiring.wired_apply,
    map_add,(C.M.positive false).starProjection_apply_eq_zero_iff.mpr ((C.routes i).F.mem _).2,
    Submodule.starProjection_eq_self_iff.mpr ((C.routes i).G.mem _),zero_add]

theorem complement_project {S : Submodule ℂ C2} [S.HasOrthogonalProjection]
    (hs : S ≤ C.M.complement i) (z : C2) :
    S.starProjection (C.U i z) = S.starProjection ((C.routes i).F.map ((C.routes i).mix z)) := by
  have h : C.M.positive false ≤ Sᗮ := orthogonal_flip (hs.trans inf_le_right)
  rw [C.target_project i (hs.trans inf_le_left),Model.Wiring.wired_apply,map_add,
    S.starProjection_apply_eq_zero_iff.mpr (h ((C.routes i).G.mem _)),add_zero]

theorem back_le (z : C2) : ‖(C.routes i).swapIn.back z‖ ≤ ‖C.privatePart i z‖ := by
  let V := (C.routes i).swapIn
  have hb : V.back z = V.back (C.privatePart i z) := by
    have hh := V.back_zero (Submodule.sub_starProjection_mem_orthogonal z)
    rwa [map_sub,sub_eq_zero] at hh
  let b := V.back z
  have he : ⟪V.map b,C.privatePart i z⟫_ℂ = ⟪b,b⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun y => ⟪b,y⟫_ℂ) hb.symm
  have hn := norm_inner_le_norm (𝕜 := ℂ) (V.map b) (C.privatePart i z)
  rw [he,V.norm_eq b (V.adj_mem _),inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),pow_two] at hn
  change ‖b‖ ≤ _
  rcases (norm_nonneg b).eq_or_lt with h|h
  · rw [← h]; exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ h).mp hn

theorem F_bound (z : C2) : ‖(C.routes i).F.map z‖ = ‖C.privatePart i z‖ := by
  rw [← (C.routes i).F.ignore z]
  exact (C.routes i).F.norm_eq _ (C.private_mem i z)

end Construction

namespace Model.Wiring
variable {M : Model} {P : M.Parts} {i : Fin 3} (L : M.Wiring P i)

theorem F_mix (z : C2) :
    L.F.map (L.mix z) = L.F.map z + (delta:ℂ) • L.J.map z +
      ((mixCos:ℂ)-1) • L.J.map (L.swapIn.back z) := by
  have hb := L.F.kill _ (M.side_le P i (L.swapIn.adj_mem z)).2
  have hs := L.F.kill ((M.side i).starProjection z) (M.side_le P i (M.sPart_mem i z)).2
  unfold mix
  rw [Slice.turn_eq,map_add,map_add,map_smul,map_smul,map_sub,map_add,hb,hs,sub_zero,
    add_zero,L.swapIn_eq,L.swapIn_eq]

theorem G_mix (z : C2) :
    L.G.map (L.mix z) = L.G.map z - (delta:ℂ) • L.G.map (L.swapIn.back z) +
      ((mixCos:ℂ)-1) • L.G.map (M.sPart i z) := by
  have ho : P.part i ≤ (M.other P i)ᗮ := orthogonal_flip inf_le_right
  have hb (x) := L.G.kill _ (ho (L.swapIn.mem x))
  unfold mix
  rw [Slice.turn_eq,map_add,map_add,map_smul,map_smul,map_sub,map_add,hb,hb,zero_sub,
    zero_add,smul_neg,← sub_eq_add_neg]
  rfl

end Model.Wiring
end OperatorPhaseRetrieval.Three

end

/-! Energy in the first positive group and the two negative groups, and
the error of replacing the second positive group by the side copy. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem cyclic_sum_three {E : Type*} [AddCommMonoid E] (f : Fin 3 → E) (i : Fin 3) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change _ = f 1 + f 2 + f 0
    ac_rfl
  · change _ = f 2 + f 0 + f 1
    ac_rfl

namespace Construction
variable (C : Construction) (i : Fin 3)

def rot (z : C2) : C2 :=
  (mixCos:ℂ) • C.M.sPart i z - (delta:ℂ) • (C.routes i).swapIn.back z

theorem rot_mem (z : C2) : C.rot i z ∈ C.M.side i :=
  (C.M.side i).sub_mem ((C.M.side i).smul_mem _ (C.M.sPart_mem i z))
    ((C.M.side i).smul_mem _ ((C.routes i).swapIn.adj_mem _))

theorem G_split (z : C2) :
    (C.routes i).G.map z =
      (C.routes i).G.map (C.M.sPart i z + C.privatePart (i+1) z + C.privatePart (i+2) z) := by
  let S := C.M.source i
  have : CompleteSpace S := (C.M.source_inv i).complete
  have hs : C.M.base ≤ S := C.M.base_le i
  have he : C.M.sPart i z = S.starProjection z - C.M.base.starProjection z := by
    have hh := residual_mem_inf hs (S.orthogonalProjectionOnto z).property
    change S.starProjection z - C.M.base.starProjection (S.starProjection z) ∈ C.M.side i at hh
    rw [proj_sub _ hs] at hh
    apply Submodule.eq_starProjection_of_mem_orthogonal hh
    rw [← sub_add]
    exact (C.M.side i)ᗮ.add_mem
      (Submodule.orthogonal_le (show C.M.side i ≤ S from inf_le_left)
        (Submodule.sub_starProjection_mem_orthogonal _))
      (orthogonal_flip inf_le_right (C.M.base.orthogonalProjectionOnto _).property)
  have hk := (C.routes i).G.kill _ (Submodule.orthogonal_le
    (show C.M.other C.P i ≤ S from inf_le_left) (Submodule.sub_starProjection_mem_orthogonal z))
  rw [map_sub,sub_eq_zero] at hk
  have ho : C.P.part i ≤ (C.M.other C.P i)ᗮ := orthogonal_flip inf_le_right
  have hp := (C.routes i).G.kill _ (ho (C.private_mem i z))
  rw [he,C.private_sum,cyclic_sum_three _ i]
  simp only [map_add,map_sub,hp]
  rw [hk]
  abel

theorem Q_false_apply (z : C2) :
    C.Q i false z =
      (C.routes i).G.map (C.rot i z + C.privatePart (i+1) z + C.privatePart (i+2) z) := by
  rw [C.Q_false,Model.Wiring.G_mix,C.G_split,rot]
  simp only [map_add,map_sub,map_smul,sub_smul,one_smul]
  abel

theorem Q_false_sq (z : C2) :
    ‖C.Q i false z‖^2 = ‖C.rot i z‖^2 + ‖C.privatePart (i+1) z‖^2 +
      ‖C.privatePart (i+2) z‖^2 := by
  have h₁ := (by decide : ∀ i : Fin 3, i+1 ≠ i) i
  have h₂ := (by decide : ∀ i : Fin 3, i+2 ≠ i) i
  have h₃ := (by decide : ∀ i : Fin 3, i+2 ≠ i+1) i
  have h := C.rot_mem i z
  have hp := C.private_mem (i+1) z
  have hq := C.private_mem (i+2) z
  have hm := (C.M.other C.P i).add_mem
    ((C.M.other C.P i).add_mem (C.M.side_le C.P i h) (C.M.private_other C.P i h₁ hp))
    (C.M.private_other C.P i h₂ hq)
  have ho (j : Fin 3) : ⟪C.rot i z,C.privatePart j z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (h.2 _ (C.P.sub j (C.private_mem j z)))
  rw [C.Q_false_apply,(C.routes i).G.norm_eq _ hm,norm_add_sq (𝕜 := ℂ),
    norm_add_sq (𝕜 := ℂ),inner_add_left,ho,ho,C.P.disjoint _ _ h₃ hq _ hp]
  simp

theorem N_apply (r : Bool) (z : C2) : C.N i r z = C.M.minus r ((C.routes i).F.map z) := by
  have h : C.M.positive true ≤ (C.M.negative r)ᗮ :=
    C.M.L.circular_orth C.M.W (by simp)
  have he (x) := (C.M.negative r).starProjection_apply_eq_zero_iff.mpr
    (h ((C.routes i).J.mem x))
  rw [N,Model.minus,Model.minus,C.complement_project i (C.M.negative_le i r),
    Model.Wiring.F_mix,map_add,map_add,map_smul,map_smul,he,he,smul_zero,smul_zero,
    add_zero,add_zero]

theorem N_le (r : Bool) (z : C2) : ‖C.N i r z‖ ≤ ‖C.privatePart i z‖ := by
  rw [C.N_apply,← C.F_bound i z]
  exact (C.M.negative r).norm_starProjection_apply_le _

theorem Q_true_apply (z : C2) :
    C.Q i true z - (delta:ℂ) • (C.routes i).J.map z =
      C.M.plus true ((C.routes i).F.map z) +
        ((mixCos:ℂ)-1) • (C.routes i).J.map ((C.routes i).swapIn.back z) := by
  have he (x) := Submodule.starProjection_eq_self_iff.mpr ((C.routes i).J.mem x)
  rw [Q,Model.plus,C.complement_project i (C.M.group_one_le i),Model.Wiring.F_mix,
    map_add,map_add,map_smul,map_smul,he,he,Model.plus]
  abel

theorem Q_true_le (z : C2) :
    ‖C.Q i true z - (delta:ℂ) • (C.routes i).J.map z‖ ≤ 3 * ‖C.privatePart i z‖ := by
  have hm : ‖(mixCos:ℂ) - 1‖ ≤ 2 := by
    have h := mixing_unit
    have he : |mixCos| ≤ 1 := by
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs]
      linarith [sq_nonneg delta]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,norm_one]
    linarith
  have hp := ((C.M.positive true).norm_starProjection_apply_le _).trans_eq (C.F_bound i z)
  have hj := ((C.routes i).J.norm_le _).trans (C.back_le i z)
  rw [C.Q_true_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  exact (add_le_add hp (mul_le_mul hm hj (norm_nonneg _) (by norm_num))).trans_eq (by ring)

end Construction
end OperatorPhaseRetrieval.Three

end

/-! Any two different settings together capture at least one eighth of
the centered input energy in their first positive groups. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem mix_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s y : E) :
    (5/8:ℝ) * ‖s‖^2 - (1/1000:ℝ) * ‖y‖^2 ≤
      ‖(mixCos:ℂ) • s - (delta:ℂ) • y‖^2 := by
  let x := (mixCos:ℂ) • s - (delta:ℂ) • y
  let b := (delta:ℂ) • y
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x b) 2
  have ha : x + b = (mixCos:ℂ) • s := sub_add_cancel _ _
  have hb : ‖b‖^2 = (1/100:ℝ)^2 * ‖y‖^2 := by
    rw [show b = (delta:ℂ) • y from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,delta]
  have hc : mixCos^2 = 1 - (1/100:ℝ)^2 := eq_sub_of_add_eq mixing_unit
  rw [ha,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hc] at hh
  change _ ≤ ‖x‖^2
  nlinarith only [hh,hb,sq_nonneg (‖x‖ - 2*‖b‖),sq_nonneg ‖s‖,sq_nonneg ‖y‖]

namespace Construction
variable (C : Construction)

theorem private_energy (z : C2) :
    ‖C.M.base.starProjection z‖^2 = ∑ i, ‖C.privatePart i z‖^2 := by
  have h (i : Fin 3) : ⟪C.privatePart i z,z⟫_ℂ = ⟪C.privatePart i z,C.privatePart i z⟫_ℂ :=
    projection_self_pair (C.P.part i) z
  have he := projection_self_pair C.M.base z
  conv_lhs at he => lhs; rw [C.private_sum]
  have ht := congrArg RCLike.re he
  simp only [sum_inner,h,map_sum,inner_self_eq_norm_sq] at ht
  exact ht.symm

theorem Q_lower (i : Fin 3) (z : C2) :
    (5/8:ℝ) * ‖C.M.sPart i z‖^2 + ‖C.M.base.starProjection z‖^2 -
      (1001/1000:ℝ) * ‖C.privatePart i z‖^2 ≤ ‖C.Q i false z‖^2 := by
  have hm := mix_lower (C.M.sPart i z) ((C.routes i).swapIn.back z)
  have hb := pow_le_pow_left₀ (norm_nonneg _) (C.back_le i z) 2
  rw [C.Q_false_sq,C.private_energy,cyclic_sum_three _ i,rot]
  linarith only [hm,hb]

theorem Q_pair {i j : Fin 3} (h : i ≠ j) (z : C2) (hz : z ∈ meanZero) :
    ‖z‖^2/8 ≤ ‖C.Q i false z‖^2 + ‖C.Q j false z‖^2 := by
  have hp := C.M.primary_energy z
  change ⟪vacuum,z⟫_ℂ = 0 at hz
  rw [constantPart_apply,hz,zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hp
  linarith only [hp,C.M.double_frame h z,C.private_pair h z,C.Q_lower i z,C.Q_lower j z,
    sq_nonneg ‖C.M.base.starProjection z‖]

end Construction
end OperatorPhaseRetrieval.Three

end

/-! Side projections preserve the total row energy. Real area is superadditive
over this orthogonal decomposition by orthogonalizing the two columns first. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
local notation "C2" => Lp ℂ 2 normalProduct

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem area_le_product (x y : E) : area x y ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [area_sq,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem area_shear (x y : E) (t : ℝ) : area x (y - t • x) = area x y := by
  have hh := area_change x y 1 0 (-t) 1
  simpa [sub_eq_add_neg,add_comm] using hh

theorem area_as_product (x y : E) : ∃ t : ℝ, area x y = ‖x‖ * ‖y - t • x‖ := by
  let t := ⟪x,y⟫_ℝ / ‖x‖^2
  have he : ⟪x,y - t • x⟫_ℝ = 0 := by
    by_cases h : x = 0
    · simp [h]
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).symm
  refine ⟨t,?_⟩
  rw [← area_shear x y t,area,he,zero_pow (by decide : 2 ≠ 0),sub_zero,← mul_pow,
    Real.sqrt_sq (by positivity)]

end

namespace Model
variable (M : Model) (i : Fin 3)

theorem side_product (x y : C2) :
    ∑ g, ‖M.Srow i g x‖ * ‖M.Srow i g y‖ ≤ ‖M.sPart i x‖ * ‖M.sPart i y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,M.side_energy,M.side_energy]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem Srow_shear (g : GroupIndex) (x y : C2) (t : ℝ) :
    M.Srow i g (y - (t:ℂ) • x) = M.Srow i g y - t • M.Srow i g x := by
  rw [← Complex.coe_smul]
  simp only [Srow,pairedMate,u,v,map_sub,map_smul]
  module

set_option maxHeartbeats 600000 in
theorem side_area (x y : C2) :
    ∑ g, area (M.Srow i g x) (M.Srow i g y) ≤ area (M.sPart i x) (M.sPart i y) := by
  obtain ⟨t,ht⟩ := area_as_product (M.sPart i x) (M.sPart i y)
  have he := M.side_product i x (y - (t:ℂ) • x)
  have hs : M.sPart i (y - (t:ℂ) • x) = M.sPart i y - t • M.sPart i x := by
    rw [map_sub,map_smul,Complex.coe_smul]
    rfl
  rw [hs] at he
  rw [ht]
  refine le_trans (Finset.sum_le_sum ?_) he
  intro g _
  rw [M.Srow_shear,← area_shear (M.Srow i g x) _ t]
  exact area_le_product _ _

end Model
end OperatorPhaseRetrieval.Three

end

/-! The two real rows of group zero give the factor 3/2 for both the
area of two columns and the product of their norms. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace TensorProduct
local notation "C2" => Lp ℂ 2 normalProduct

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem product_rows (u₁ u₂ v₁ v₂ : E) (s : ℝ) (hs : s^2 = 3/4) :
    (3/2 : ℝ) * (‖u₁‖ * ‖u₂‖) + (1/2 : ℝ) * (‖v₁‖ * ‖v₂‖) ≤
      ‖(-s) • u₁ + (1/2 : ℝ) • v₁‖ * ‖(-s) • u₂ + (1/2 : ℝ) • v₂‖ +
      ‖s • u₁ + (1/2 : ℝ) • v₁‖ * ‖s • u₂ + (1/2 : ℝ) • v₂‖ +
      ‖v₁‖ * ‖v₂‖ := by
  let c : ℝ := 1/2
  have he :
      ((-s) • u₁ + c • v₁) ⊗ₜ[ℝ] ((-s) • u₂ + c • v₂) +
      (s • u₁ + c • v₁) ⊗ₜ[ℝ] (s • u₂ + c • v₂) =
      (2*s^2) • (u₁ ⊗ₜ[ℝ] u₂) + (2*c^2) • (v₁ ⊗ₜ[ℝ] v₂) := by
    simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
    module
  have h := norm_add_le (((-s) • u₁ + c • v₁) ⊗ₜ[ℝ] ((-s) • u₂ + c • v₂))
    ((s • u₁ + c • v₁) ⊗ₜ[ℝ] (s • u₂ + c • v₂))
  rw [he] at h
  have ha := norm_sub_norm_le ((2*s^2) • (u₁ ⊗ₜ[ℝ] u₂)) (-(2*c^2) • (v₁ ⊗ₜ[ℝ] v₂))
  rw [neg_smul,norm_neg,sub_neg_eq_add,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at ha
  have hb := ha.trans h
  simp only [TensorProduct.norm_tmul,hs,c] at hb
  linarith only [hb]

end

attribute [local instance] InnerProductSpace.complexToReal

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem frame_rows (f : E → E → ℝ) (hn : ∀ x y, 0 ≤ f x y)
    (h : ∀ u₁ u₂ v₁ v₂ : E, ∀ s : ℝ, s^2 = 3/4 →
      (3/2:ℝ) * f u₁ u₂ + (1/2:ℝ) * f v₁ v₂ ≤
        f ((-s) • u₁ + (1/2:ℝ) • v₁) ((-s) • u₂ + (1/2:ℝ) • v₂) +
        f (s • u₁ + (1/2:ℝ) • v₁) (s • u₂ + (1/2:ℝ) • v₂) + f v₁ v₂)
    (j : Fin 3) (u₁ u₂ v₁ v₂ : E) :
    (3/2:ℝ) * f u₁ u₂ ≤ ∑ i, f (selectMate i (j,false) u₁ v₁)
      (selectMate i (j,false) u₂ v₂) := by
  let s := Real.sqrt 3 / 2
  have hs : s^2 = 3/4 := by
    rw [show s = Real.sqrt 3 / 2 from rfl,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have h₁ (u v : E) : selectMate (j+1) (j,false) u v =
      (-s) • u + (1/2:ℝ) • v := by
    rw [mate_next (j,false)]
    simp [pairedMate,alpha,beta,s,← Complex.coe_smul]
  have h₂ (u v : E) : selectMate (j+2) (j,false) u v =
      s • u + (1/2:ℝ) • v := by
    rw [mate_last (j,false)]
    simp [pairedMate,alpha,beta,s,← Complex.coe_smul]
  rw [cyclic_sum_three _ j,mate_self (j,false),mate_self (j,false),h₁,h₁,h₂,h₂]
  linarith only [h u₁ u₂ v₁ v₂ s hs,hn v₁ v₂]

end

namespace Model
variable (M : Model)

theorem side_frame (f : M.data → M.data → ℝ) (hn : ∀ x y, 0 ≤ f x y)
    (h : ∀ j (u₁ u₂ v₁ v₂ : M.data), (3/2:ℝ) * f u₁ u₂ ≤
      ∑ i, f (selectMate i (j,false) u₁ v₁) (selectMate i (j,false) u₂ v₂))
    (x y : C2) :
    (3/2:ℝ) * ∑ j, f (M.u (j,false) x) (M.u (j,false) y) ≤
      ∑ i, ∑ g, f (M.Srow i g x) (M.Srow i g y) := by
  rw [Finset.mul_sum,Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (h j (M.u _ x) (M.u _ y) (M.v (j,false) x) (M.v (j,false) y)).trans
    (Finset.single_le_sum (f := fun r => ∑ i, f (M.Srow i (j,r) x) (M.Srow i (j,r) y))
      (fun r _ => Finset.sum_nonneg fun i _ => hn _ _) (Finset.mem_univ false))

theorem area_frame (x y : C2) :
    (3/2:ℝ) * ∑ i, area (M.u (i,false) x) (M.u (i,false) y) ≤
      ∑ i, area (M.sPart i x) (M.sPart i y) := by
  have hn (u v : M.data) : 0 ≤ area u v := Real.sqrt_nonneg _
  exact (M.side_frame area hn (frame_rows area hn area_rows) x y).trans
    (Finset.sum_le_sum fun i _ => M.side_area i x y)

theorem product_frame (x y : C2) :
    (3/2:ℝ) * ∑ i, ‖M.u (i,false) x‖ * ‖M.u (i,false) y‖ ≤
      ∑ i, ‖M.sPart i x‖ * ‖M.sPart i y‖ := by
  let f (u v : M.data) := ‖u‖ * ‖v‖
  have hn (u v : M.data) : 0 ≤ f u v := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (M.side_frame f hn (frame_rows f hn product_rows) x y).trans
    (Finset.sum_le_sum fun i _ => M.side_product i x y)

end Model
end OperatorPhaseRetrieval.Three

end
