import OperatorPhaseRetrieval.Three.Construction
import OperatorPhaseRetrieval.Three.ZeroSum

/-! Exact cancellation on the constructed unitaries. The input of a
principal test is the same earlier signal in each of the three settings. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem next_ne (i : Fin 3) : i + 1 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i) i
theorem last_ne (i : Fin 3) : i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 2 ≠ i) i
theorem last_ne_next (i : Fin 3) : i + 2 ≠ i + 1 :=
  (by decide : ∀ i : Fin 3, i + 2 ≠ i + 1) i

theorem cyclic_choice (j : Cell) :
    rowChoice j.1 j = ⟨1,0,by simp⟩ ∧
    rowChoice (j.1+1) j = ⟨alpha j.2.1,beta,alpha_beta _⟩ ∧
    rowChoice (j.1+2) j = ⟨star (alpha j.2.1),-beta,alpha_beta_other _⟩ := by
  simp [rowChoice]

def weightT (r : Bool) := 2 * (alpha r).re

theorem push_sum {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {A : CutFamily T} (D : InputLabels A) (W : WhiteNoise T) (s : SymbolIndex A) (x : C2) :
    (weightT s.1.2.1 : ℂ) • InputLabels.push D W s.1.1 s x =
      InputLabels.push D W (s.1.1+1) s x + InputLabels.push D W (s.1.1+2) s x := by
  obtain ⟨h₁,h₂,h₃⟩ := cyclic_choice s.1
  simp only [InputLabels.push,h₁,h₂,h₃,RowChoice.first,star_one,star_zero,one_smul,
    zero_smul,add_zero,star_star,weightT]
  obtain ⟨he,hz⟩ := adjoint_rows_cancel (alpha s.1.2.1) beta (InputLabels.input D W s false x)
  rw [he]
  simp only [star_neg,neg_smul]; abel

namespace Construction
variable (C : Construction)

def lateArray (i : Fin 3) (y : C2) := C.M.I.coeff (C.U i y)

def principalTest (i : Fin 3) (s : SymbolIndex clockCuts) (x y : C2) :=
  let p := C.M.L.place i s.1 s.2
  ⟪p.prev C.M.W (C.U i x),contract (C.M.W.letter p.later) (C.lateArray i y)⟫_ℂ

theorem principal_eq (i : Fin 3) (s : SymbolIndex clockCuts) (x y : C2)
    (hx : C.M.part s.2.start x = x) :
    C.principalTest i s x y = ⟪InputLabels.push C.M.D C.M.W i s x,y⟫_ℂ :=
  (C.M.I.pair_past ((C.M.L.place i s.1 s.2).outerWord C.M.W (C.U i x)) (C.U i y)).symm.trans
    (C.branch_pair i s x hx y)

theorem principal_sum (s : SymbolIndex clockCuts) (x y : C2)
    (hx : C.M.part s.2.start x = x) :
    (weightT s.1.2.1 : ℂ) * C.principalTest s.1.1 s x y =
      C.principalTest (s.1.1+1) s x y + C.principalTest (s.1.1+2) s x y := by
  simp only [C.principal_eq _ _ _ _ hx]
  rw [← inner_add_left,← push_sum,inner_smul_left,Complex.conj_ofReal]

theorem principal_moments (s : SymbolIndex clockCuts) (x y f g : C2)
    (hx : C.M.part s.2.start x = x) (hy : C.M.part s.2.start y = y) :
    let m := fun i => (C.principalTest i s x g - C.principalTest i s y f).im
    weightT s.1.2.1 * m s.1.1 = m (s.1.1+1) + m (s.1.1+2) := by
  intro m
  have he := congrArg Complex.im (C.principal_sum s x g hx)
  have hh := congrArg Complex.im (C.principal_sum s y f hy)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im] at he hh
  simp only [m,Complex.sub_im]
  linarith

end Construction
end OperatorPhaseRetrieval.Three

end

/-! Common coefficient spaces for each group of the double inputs.
The passive label of one reference channel is the concrete model of the
deterministic pair space. All other channels use the same generator Gram. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

abbrev GroupIndex := Fin 3 × Bool
abbrev InputIndex := GroupIndex × Bool
abbrev PairIndex := Bool × PairLabel clockCuts

def PairIndex.symbol (g : GroupIndex) (s : PairIndex) : SymbolIndex clockCuts :=
  ((g.1,g.2,s.1),s.2)

namespace Model
variable (M : Model)

def label (g : GroupIndex) (s : PairIndex) :=
  M.W.letter (M.L.passive (g.1,g.2,s.1) s.2.later s.2.earlier)

theorem label_gram (g : GroupIndex) (s t : PairIndex) :
    ⟪M.label g s,M.label g t⟫_ℂ = if s.1 = t.1 then s.2.gram t.2 else 0 := by
  unfold label LabelSystem.passive
  rw [M.W.letter_inner]
  by_cases h : s.1 = t.1
  · rw [h,if_pos rfl,LinearIsometry.inner_map_map,M.L.pack.gram,PairLabel.gram,
      Complex.ofReal_mul]
  · rw [if_neg h,M.L.C.orth _ _ (by simpa using h),Complex.ofReal_zero]

abbrev pairSpace := generated (M.label (0,false))
abbrev pair (s : PairIndex) : M.pairSpace := generator (M.label (0,false)) s

theorem label_isometry (g : GroupIndex) :
    ∃ V : M.pairSpace →ₗᵢ[ℂ] C2, ∀ s, V (M.pair s) = M.label g s := by
  refine isometry_of_total _ _ (generator_total _) ?_
  intro s t
  exact (M.label_gram (0,false) s t).trans (M.label_gram g s t).symm

def route (g : GroupIndex) : M.pairSpace →ₗᵢ[ℂ] C2 := (M.label_isometry g).choose

theorem route_pair (g : GroupIndex) (s : PairIndex) :
    M.route g (M.pair s) = M.label g s := (M.label_isometry g).choose_spec s

structure Entry where
  index : PairIndex
  past : C2
  before : M.part index.2.start past = past

def entry (w : M.Entry) := tens (M.pair w.index) w.past
abbrev data := generated M.entry
abbrev basisEntry (w : M.Entry) := generator M.entry w

def input (j : InputIndex) (w : M.Entry) :=
  InputLabels.input M.D M.W (PairIndex.symbol j.1 w.index) j.2 w.past

theorem input_gram (j k : InputIndex) (w z : M.Entry) :
    ⟪M.input j w,M.input k z⟫_ℂ =
      if j = k then ⟪M.basisEntry w,M.basisEntry z⟫_ℂ else 0 := by
  have he : ⟪M.basisEntry w,M.basisEntry z⟫_ℂ =
      ⟪M.label (0,false) w.index,M.label (0,false) z.index⟫_ℂ * ⟪w.past,z.past⟫_ℂ :=
    tens_inner _ _ _ _
  refine (InputLabels.input_inner M.D M.W (PairIndex.symbol j.1 w.index)
    (PairIndex.symbol k.1 z.index) j.2 k.2 w.past z.past w.before z.before).trans ?_
  rw [he,M.label_gram]
  simp only [PairIndex.symbol,Prod.mk.injEq]
  by_cases h : j = k
  · subst k
    by_cases hw : w.index.1 = z.index.1 <;> simp [hw]
  · have hh : ¬ (j.1.1 = k.1.1 ∧ j.1.2 = k.1.2 ∧ w.index.1 = z.index.1) ∨ j.2 ≠ k.2 := by
      by_cases he : j.2 = k.2
      · exact .inl fun p => h (Prod.ext (Prod.ext p.1 p.2.1) he)
      · exact .inr he
    rw [if_neg h,if_neg (fun p => hh.elim (fun h => h p.1) (fun h => h p.2))]

theorem embed_input (j : InputIndex) :
    ∃ U : M.data →ₗᵢ[ℂ] C2, ∀ w, U (M.basisEntry w) = M.input j w := by
  refine isometry_of_total _ _ (generator_total _) ?_
  intro w z
  exact ((M.input_gram j j w z).trans (if_pos rfl)).symm

def insert (j : InputIndex) : M.data →ₗᵢ[ℂ] C2 := (M.embed_input j).choose

theorem insert_entry (j : InputIndex) (w : M.Entry) :
    M.insert j (M.basisEntry w) = M.input j w := (M.embed_input j).choose_spec w

theorem insert_orth {j k : InputIndex} (h : j ≠ k) (v w : M.data) :
    ⟪M.insert j v,M.insert k w⟫_ℂ = 0 := by
  apply Total.orthogonal (generator_total M.entry) (generator_total M.entry)
    (M.insert j).toContinuousLinearMap (M.insert k).toContinuousLinearMap _ v w
  intro a b
  change ⟪M.insert j (M.basisEntry a),M.insert k (M.basisEntry b)⟫_ℂ = _
  rw [M.insert_entry,M.insert_entry,M.input_gram,if_neg h]

end Model
end OperatorPhaseRetrieval.Three

end

/-! Analysis and synthesis on the common double group spaces. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Model
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (M : Model)

def take (j : InputIndex) : C2 →L[ℂ] M.data :=
  ContinuousLinearMap.adjoint (M.insert j).toContinuousLinearMap

theorem take_inner (j : InputIndex) (x : M.data) (z : C2) :
    ⟪x,M.take j z⟫_ℂ = ⟪M.insert j x,z⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem take_self (j : InputIndex) (x : M.data) :
    M.take j (M.insert j x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [M.take_inner,LinearIsometry.inner_map_map]

theorem take_other {j k : InputIndex} (h : j ≠ k) (x : M.data) :
    M.take j (M.insert k x) = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [M.take_inner,M.insert_orth h,inner_zero_right]

theorem take_entry (j : InputIndex) (w : M.Entry) (z : C2) :
    ⟪M.basisEntry w,M.take j z⟫_ℂ = ⟪M.input j w,z⟫_ℂ :=
  (M.take_inner _ _ _).trans (congrArg (fun x => ⟪x,z⟫_ℂ) (M.insert_entry j w))

theorem mem_seed (z : C2) :
    z ∈ InputLabels.seed M.D M.W ↔ ∀ j, M.take j z = 0 := by
  constructor
  · intro h j
    apply Total.zero (generator_total M.entry)
    intro w
    exact (M.take_entry j w z).trans (h (PairIndex.symbol j.1 w.index,j.2) w.past w.before)
  · intro h
    rintro ⟨⟨⟨i,r,d⟩,s⟩,k⟩ x hx
    let w : M.Entry := ⟨(d,s),x,hx⟩
    have hh := M.take_entry ((i,r),k) w z
    rw [h,inner_zero_right] at hh
    exact hh.symm

theorem insert_perp_seed (j : InputIndex) (x : M.data) :
    M.insert j x ∈ (InputLabels.seed M.D M.W)ᗮ := by
  intro z hz
  rw [inner_eq_zero_symm,← M.take_inner,(M.mem_seed z).mp hz,inner_zero_right]

theorem total_components {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (v : ι → F →ₗᵢ[ℂ] E) (w : ι → E →L[ℂ] F)
    (h₁ : ∀ j x, w j (v j x) = x)
    (h₂ : ∀ {i j}, i ≠ j → ∀ x, w i (v j x) = 0)
    (h₃ : ∀ j x, v j x ∈ Sᗮ)
    (h₄ : ∀ z, z ∈ S ↔ ∀ j, w j z = 0)
    (z : E) : S.starProjection z + ∑ j, v j (w j z) = z := by
  classical
  have he : z - ∑ j, v j (w j z) ∈ S := by
    apply (h₄ _).mpr
    intro i
    rw [map_sub,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),h₁,sub_self]
    exact fun j _ h => h₂ h.symm _
  have hh : S.starProjection z = z - ∑ j, v j (w j z) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal he
    rw [sub_sub_cancel]
    exact Sᗮ.sum_mem (fun j _ => h₃ j _)
  rw [hh,sub_add_cancel]

abbrev core := InputLabels.seed M.D M.W

def primary (x : C2) := M.core.starProjection x

theorem reconstruction (x : C2) : M.primary x + ∑ j, M.insert j (M.take j x) = x :=
  total_components M.core M.insert M.take M.take_self (fun h => M.take_other h)
    M.insert_perp_seed M.mem_seed x

theorem insert_norm (j : InputIndex) (x : M.data) : ‖M.insert j x‖ = ‖x‖ :=
  (M.insert j).norm_map _

theorem take_norm (j : InputIndex) (x : C2) : ‖M.take j x‖ ≤ ‖x‖ := by
  have h := (M.take j).le_opNorm x
  have hu : ‖M.take j‖ ≤ 1 := by
    rw [take,ContinuousLinearMap.adjoint.norm_map]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hu)

end OperatorPhaseRetrieval.Three.Model

end

/-! Parseval identities for the independent input coordinates. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem projection_self_pair (S : Submodule ℂ E) [S.HasOrthogonalProjection] (x : E) :
    ⟪S.starProjection x,x⟫_ℂ = ⟪S.starProjection x,S.starProjection x⟫_ℂ := by
  have he := S.inner_right_of_mem_orthogonal (S.orthogonalProjectionOnto x).property
    (Submodule.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right,sub_eq_zero] at he
  exact he

end

namespace Model
variable (M : Model)

theorem input_energy (z : C2) :
    ‖z‖^2 = ‖M.primary z‖^2 + ∑ j, ‖M.take j z‖^2 := by
  have hh : ⟪M.primary z,z⟫_ℂ = ⟪M.primary z,M.primary z⟫_ℂ :=
    projection_self_pair M.core z
  have he (j : InputIndex) : ⟪M.insert j (M.take j z),z⟫_ℂ = ⟪M.take j z,M.take j z⟫_ℂ :=
    (M.take_inner _ _ _).symm
  have hk := congrArg (fun u : C2 => RCLike.re ⟪u,z⟫_ℂ) (M.reconstruction z)
  simp only [inner_add_left,hh,sum_inner,he,map_add,map_sum,inner_self_eq_norm_sq] at hk
  exact hk.symm

abbrev u (j : GroupIndex) (x : C2) := M.take (j,false) x
abbrev v (j : GroupIndex) (x : C2) := M.take (j,true) x

theorem group_energy (z : C2) :
    ‖z‖^2 = ‖M.primary z‖^2 + ∑ j, (‖M.u j z‖^2 + ‖M.v j z‖^2) := by
  rw [M.input_energy,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool,add_comm]

theorem primary_orth (x : C2) (hx : x ∈ M.coreᗮ) : M.primary x = 0 :=
  M.core.starProjection_apply_eq_zero_iff.mpr hx

theorem side_perp (i : Fin 3) : M.side i ≤ M.coreᗮ := by
  intro x hx z hz
  have hh : z - constantPart z ∈ M.base :=
    ⟨M.core.sub_mem hz (M.core.smul_mem _ (InputLabels.seed_constant _ _)),remove_constant _⟩
  have he := hx.2 _ hh
  have h₀ : ⟪vacuum,x⟫_ℂ = 0 := hx.1.2
  rwa [inner_sub_left,constantPart_apply,inner_smul_left,h₀,mul_zero,sub_zero] at he

end Model
end OperatorPhaseRetrieval.Three

end

/-! Energy accounting for closed orthogonal subspaces and their images. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem residual_energy (M : Submodule ℂ E) [M.HasOrthogonalProjection] (x : E) :
    ‖x - M.starProjection x‖^2 = ‖x‖^2 - ‖M.starProjection x‖^2 := by
  have he := M.inner_right_of_mem_orthogonal (M.orthogonalProjectionOnto x).property
    (Submodule.sub_starProjection_mem_orthogonal x)
  have hh := norm_add_sq (𝕜 := ℂ) (M.starProjection x) (x - M.starProjection x)
  have ho : ⟪M.starProjection x,x - M.starProjection x⟫_ℂ = 0 := he
  rw [ho,map_zero,add_sub_cancel] at hh
  linarith

theorem projection_energy_le {M : Submodule ℂ E} [M.HasOrthogonalProjection]
    {N : Submodule ℂ F} [N.HasOrthogonalProjection] (U : E ≃ₗᵢ[ℂ] F)
    (h : ∀ x ∈ M, U x ∈ N) (x : E) :
    ‖M.starProjection x‖ ≤ ‖N.starProjection (U x)‖ := by
  let z := M.starProjection x
  have hz : z ∈ M := (M.orthogonalProjectionOnto x).property
  have ho := N.inner_right_of_mem_orthogonal (h z hz) (Submodule.sub_starProjection_mem_orthogonal (U x))
  rw [inner_sub_right,sub_eq_zero,U.inner_map_map] at ho
  have he : ⟪U z,N.starProjection (U x)⟫_ℂ = ⟪z,z⟫_ℂ :=
    ho.symm.trans (projection_self_pair M x)
  have hh := norm_inner_le_norm (𝕜 := ℂ) (U z) (N.starProjection (U x))
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,U.norm_map,
    abs_of_nonneg (norm_nonneg _)] at hh
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with h'|h'
  · rw [← h']; exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ h').mp (by rwa [← pow_two])

theorem projection_le {S R : Submodule ℂ E} [S.HasOrthogonalProjection]
    [R.HasOrthogonalProjection] (h : S ≤ R) (x : E) :
    ‖S.starProjection x‖ ≤ ‖R.starProjection x‖ :=
  projection_energy_le (M := S) (N := R) (LinearIsometryEquiv.refl ℂ E) (fun _ hx => h hx) x

theorem proj_sub (S : Submodule ℂ E) [S.HasOrthogonalProjection] {R : Submodule ℂ E}
    [R.HasOrthogonalProjection] (h : S ≤ R) (x : E) :
    S.starProjection (R.starProjection x) = S.starProjection x := by
  have h₀ : x - R.starProjection x ∈ Sᗮ :=
    Submodule.orthogonal_le h (Submodule.sub_starProjection_mem_orthogonal _)
  have he := S.starProjection_apply_eq_zero_iff.mpr h₀
  rwa [map_sub,sub_eq_zero,eq_comm] at he

theorem orthogonal_sum_bound {S R : Submodule ℂ E} [S.HasOrthogonalProjection]
    [R.HasOrthogonalProjection] (h : S ≤ Rᗮ) (x : E) :
    ‖S.starProjection x‖^2 + ‖R.starProjection x‖^2 ≤ ‖x‖^2 := by
  have hv : S.starProjection x ∈ Rᗮ := h (S.orthogonalProjectionOnto x).property
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (R.norm_starProjection_apply_le (x-S.starProjection x)) 2
  rw [map_sub,R.starProjection_apply_eq_zero_iff.mpr hv,sub_zero,residual_energy] at hh
  linarith

theorem inside_sum_bound {S R M : Submodule ℂ E} [S.HasOrthogonalProjection]
    [R.HasOrthogonalProjection] [M.HasOrthogonalProjection] (h : S ≤ Rᗮ)
    (hs : S ≤ M) (hr : R ≤ M) (x : E) :
    ‖S.starProjection x‖^2 + ‖R.starProjection x‖^2 ≤ ‖M.starProjection x‖^2 := by
  have hh := orthogonal_sum_bound h (M.starProjection x)
  rwa [proj_sub _ hs,proj_sub _ hr] at hh

end OperatorPhaseRetrieval.Three

end

/-! The projection on the complementary row space reads precisely the
stack of S rows, and its energy is their sum of squares. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

def choice (i : Fin 3) (g : GroupIndex) := rowChoice i (g.1,g.2,false)

theorem choice_eq (i : Fin 3) (g : GroupIndex) (d : Bool) :
    rowChoice i (g.1,g.2,d) = choice i g := rfl

namespace Model
variable (M : Model) (i : Fin 3) (g : GroupIndex)

def Trow (x : C2) := pairedRow (choice i g).a (choice i g).b (M.u g x) (M.v g x)
def Srow (x : C2) := pairedMate (choice i g).a (choice i g).b (M.u g x) (M.v g x)

theorem Trow_entry (w : M.Entry) (x : C2) :
    ⟪M.basisEntry w,M.Trow i g x⟫_ℂ =
    ⟪InputLabels.push M.D M.W i (PairIndex.symbol g w.index) w.past,x⟫_ℂ := by
  change ⟪M.basisEntry w,pairedRow _ _ (M.take (g,false) x) (M.take (g,true) x)⟫_ℂ =
    ⟪(choice i g).first (M.input (g,false) w) (M.input (g,true) w),x⟫_ℂ
  simp only [pairedRow,RowChoice.first,inner_add_right,inner_smul_right,
    inner_add_left,inner_smul_left,starRingEnd_apply,star_star,M.take_entry]

theorem Srow_entry (w : M.Entry) (x : C2) :
    ⟪M.basisEntry w,M.Srow i g x⟫_ℂ =
    ⟪InputLabels.side M.D M.W i (PairIndex.symbol g w.index) w.past,x⟫_ℂ := by
  change ⟪M.basisEntry w,pairedMate _ _ (M.take (g,false) x) (M.take (g,true) x)⟫_ℂ =
    ⟪(choice i g).other (M.input (g,false) w) (M.input (g,true) w),x⟫_ℂ
  simp only [pairedMate,RowChoice.other,inner_add_right,inner_smul_right,
    inner_add_left,inner_smul_left,starRingEnd_apply,star_neg,M.take_entry]

theorem Trow_terminal {x : C2} (hx : x ∈ InputLabels.terminal M.D M.W i) :
    M.Trow i g x = 0 := by
  apply Total.zero (generator_total M.entry)
  exact fun w => (M.Trow_entry i g w x).trans (hx _ _ w.before)

theorem side_entry (w : M.Entry) :
    InputLabels.side M.D M.W i (PairIndex.symbol g w.index) w.past ∈ M.side i := by
  have h : InputLabels.side M.D M.W i (PairIndex.symbol g w.index) w.past ∈ M.coreᗮ := by
    intro z hz
    rw [inner_eq_zero_symm,← M.Srow_entry]
    have he := (M.mem_seed z).mp hz
    simp [Srow,pairedMate,u,v,he]
  refine ⟨⟨InputLabels.side_mem _ _ _ _ _ w.before,?_⟩,Submodule.orthogonal_le inf_le_left h⟩
  exact h _ (InputLabels.seed_constant _ _)

instance complete_side : CompleteSpace (M.side i) := (M.side_inv i).complete

def sPart := (M.side i).starProjection

theorem sPart_mem (x : C2) : M.sPart i x ∈ M.side i :=
  ((M.side i).orthogonalProjectionOnto _).property

theorem read_side (x : C2) : M.Srow i g (M.sPart i x) = M.Srow i g x := by
  apply Total.eq_inner (generator_total M.entry)
  intro w
  have hh := (M.side i).inner_right_of_mem_orthogonal (M.side_entry i g w)
    (Submodule.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right,sub_eq_zero] at hh
  exact (M.Srow_entry _ _ _ _).trans (hh.symm.trans (M.Srow_entry _ _ _ _).symm)

theorem rotation_energy (x : C2) :
    ‖M.Trow i g x‖^2 + ‖M.Srow i g x‖^2 = ‖M.u g x‖^2 + ‖M.v g x‖^2 := by
  have he := row_inner _ _ (choice i g).unit (M.u g x) (M.v g x) (M.u g x) (M.v g x)
  have hh := congrArg RCLike.re he
  simp only [map_add,inner_self_eq_norm_sq] at hh
  exact hh

theorem side_component (x : C2) :
    ‖M.u g (M.sPart i x)‖^2 + ‖M.v g (M.sPart i x)‖^2 = ‖M.Srow i g x‖^2 := by
  refine (M.rotation_energy i g (M.sPart i x)).symm.trans ?_
  have h := M.Trow_terminal i g (M.sPart_mem i x).1.1
  have hz : ‖M.Trow i g (M.sPart i x)‖^2 = 0 :=
    (congrArg (fun y : M.data => ‖y‖^2) h).trans (by simp)
  exact (congrArg₂ (· + ·) hz
    (congrArg (fun y : M.data => ‖y‖ ^ 2) (M.read_side i g x))).trans (zero_add _)

theorem side_energy (x : C2) : ‖M.sPart i x‖^2 = ∑ g, ‖M.Srow i g x‖^2 := by
  have hh := M.group_energy (M.sPart i x)
  rw [M.primary_orth _ (M.side_perp i (M.sPart_mem i x)),norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add] at hh
  exact hh.trans (Finset.sum_congr rfl fun j _ => M.side_component i j x)

end Model
end OperatorPhaseRetrieval.Three

end

/-! At a setting i every private block other than i and the entire side
space are visible in the active first Gaussian order. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace Model
variable (M : Model) (P : M.Parts) (i : Fin 3)

abbrev visible := M.W.activeSpace M.L.activeSpace

theorem channel_visible (d : Direction) (x : Signal) :
    (M.L.mode M.W d).vector x ∈ M.visible :=
  (generator (fun y : M.L.activeSpace => M.W.letter y.val)
    ⟨_,M.L.C.mem_group (Set.mem_range_self d) x⟩).property

theorem sign_visible (r k : Bool) : (M.L.circular M.W r k).space ≤ M.visible := by
  refine Submodule.topologicalClosure_minimal _ ?_ (show IsClosed (M.visible : Set C2) from
    isClosed_closure)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact M.visible.smul_mem _ (M.visible.sub_mem (M.channel_visible _ _)
    (M.visible.smul_mem _ (M.visible.smul_mem _ (M.channel_visible _ _))))

theorem other_visible (L : M.Wiring P i) {x : C2} (hx : x ∈ M.other P i) :
    L.wired.plus x ∈ M.visible := by
  have hb : L.swapIn.back x = 0 := L.swapIn.back_zero hx.2
  have hz : L.F.map x = 0 := L.F.kill x hx.2
  have hs : L.F.map ((M.side i).starProjection x) = 0 :=
    L.F.kill _ (M.side_le P i (M.sPart_mem i x)).2
  have he : L.F.map (L.mix x) = (delta:ℂ) • L.J.map x := by
    unfold Wiring.mix
    rw [Slice.turn_eq,hb,map_zero,sub_zero,zero_add,map_add,map_add,map_smul,map_smul,
      hz,hs,L.swapIn_eq,smul_zero,add_zero,zero_add]
  have h₀ : ⟪vacuum,x⟫_ℂ = 0 := hx.1.2
  rw [Slice.plus_apply,constantPart_apply,h₀,zero_smul,zero_add,L.wired_apply,he]
  exact M.visible.add_mem (M.visible.smul_mem _ (M.sign_visible true true (L.J.mem _)))
    (M.sign_visible false true (L.G.mem _))

instance complete_other : CompleteSpace (M.other P i) :=
  ((M.source_inv i).inf (P.rich i).toInvariant.orth).complete

theorem private_other {j : Fin 3} (h : j ≠ i) : P.part j ≤ M.other P i :=
  le_inf ((P.sub _).trans (M.base_le i)) (P.disjoint _ _ h)

end Model

namespace Construction
variable (C : Construction) (i : Fin 3)

def vis (x : C2) := C.M.visible.starProjection (C.U i x)

theorem other_le (x : C2) :
    ‖(C.M.other C.P i).starProjection x‖ ≤ ‖C.vis i x‖ := by
  refine projection_energy_le (M := C.M.other C.P i) (N := C.M.visible) (C.U i) ?_ x
  intro y hy
  rw [C.seed i y hy.1.1]
  exact C.M.other_visible _ _ _ hy

theorem vis_le (x : C2) :
    ‖C.vis i x‖ ≤ ‖C.M.W.linearSpace.starProjection (C.U i x)‖ :=
  projection_le (C.M.W.active_le _) _

theorem side_le (x : C2) : ‖C.M.sPart i x‖ ≤ ‖C.M.W.linearSpace.starProjection (C.U i x)‖ :=
  (projection_le (C.M.side_le C.P i) _).trans ((C.other_le i x).trans (C.vis_le i x))

theorem Srow_le (g : GroupIndex) (x : C2) :
    ‖C.M.Srow i g x‖ ≤ ‖C.M.W.linearSpace.starProjection (C.U i x)‖ := by
  refine le_trans ?_ (C.side_le i x)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [C.M.side_energy]
  exact Finset.single_le_sum (f := fun j => ‖C.M.Srow i j x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

end Construction
end OperatorPhaseRetrieval.Three

end

/-! Any two different settings capture at least one fifth of the energy
of every double input in their complementary rows. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem three_cases (i j : Fin 3) : i = j ∨ i = j+1 ∨ i = j+2 :=
  (by decide : ∀ i j : Fin 3, i = j ∨ i = j+1 ∨ i = j+2) i j

def selectMate (i : Fin 3) (g : GroupIndex) (u v : E) :=
  pairedMate (choice i g).a (choice i g).b u v

theorem mate_self (g : GroupIndex) (u v : E) : selectMate g.1 g u v = v := by
  simp [selectMate,choice,rowChoice,pairedMate]

theorem mate_next (g : GroupIndex) (u v : E) :
    selectMate (g.1+1) g u v = pairedMate (alpha g.2) beta u v := by
  unfold selectMate choice
  rw [(cyclic_choice (g.1,g.2,false)).2.1]

theorem mate_last (g : GroupIndex) (u v : E) :
    selectMate (g.1+2) g u v = pairedMate (star (alpha g.2)) (-beta) u v := by
  unfold selectMate choice
  rw [(cyclic_choice (g.1,g.2,false)).2.2]

theorem cyclic_frame (g : GroupIndex) (u v : E) {i j : Fin 3} (h : i ≠ j) :
    (‖u‖^2 + ‖v‖^2)/5 ≤ ‖selectMate i g u v‖^2 + ‖selectMate j g u v‖^2 := by
  have ha := row_frame_single (-star beta) (star (alpha g.2))
    (by rw [norm_neg,norm_star,beta_energy]) (by rw [norm_star,alpha_energy]) u v
  have hb := row_frame_single (-star (-beta)) (star (star (alpha g.2)))
    (by rw [norm_neg,norm_star,norm_neg,beta_energy]) (by rw [norm_star,norm_star,alpha_energy]) u v
  have h₁ : (‖u‖^2+‖v‖^2)/5 ≤ ‖selectMate (g.1+1) g u v‖^2 +
      ‖selectMate g.1 g u v‖^2 := by rw [mate_self,mate_next]; exact ha
  have h₂ : (‖u‖^2+‖v‖^2)/5 ≤ ‖selectMate (g.1+2) g u v‖^2 +
      ‖selectMate g.1 g u v‖^2 := by rw [mate_self,mate_last]; exact hb
  have h₃ : (‖u‖^2+‖v‖^2)/5 ≤ ‖selectMate (g.1+1) g u v‖^2 +
      ‖selectMate (g.1+2) g u v‖^2 := by
    rw [mate_next,mate_last]; exact frame_mixed _ _ _
  rcases three_cases i g.1 with rfl|rfl|rfl <;>
    rcases three_cases j g.1 with rfl|rfl|rfl
  · exact (h rfl).elim
  · rw [add_comm (‖selectMate _ _ _ _‖^2)]; exact h₁
  · rw [add_comm (‖selectMate _ _ _ _‖^2)]; exact h₂
  · exact h₁
  · exact (h rfl).elim
  · exact h₃
  · exact h₂
  · rw [add_comm (‖selectMate _ _ _ _‖^2)]; exact h₃
  · exact (h rfl).elim

end

theorem Model.double_frame (M : Model) {i j : Fin 3} (h : i ≠ j) (x : C2) :
    (‖x‖^2 - ‖M.primary x‖^2) / 5 ≤ ‖M.sPart i x‖^2 + ‖M.sPart j x‖^2 := by
  rw [M.side_energy,M.side_energy,M.group_energy,add_sub_cancel_left,Finset.sum_div]
  refine le_trans ?_ (le_of_eq (Finset.sum_add_distrib (f := fun g => ‖M.Srow i g x‖^2)
    (g := fun g => ‖M.Srow j g x‖^2)))
  exact Finset.sum_le_sum fun g _ => cyclic_frame g (M.u g x) (M.v g x) h

end OperatorPhaseRetrieval.Three

end

/-! Separating the scalar, private, and double-input energies. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem relative_energy {S R : Submodule ℂ C2} (h : S ≤ R)
    [S.HasOrthogonalProjection] [R.HasOrthogonalProjection] [(R ⊓ Sᗮ).HasOrthogonalProjection]
    (x : C2) :
    ‖(R ⊓ Sᗮ).starProjection x‖^2 = ‖R.starProjection x‖^2 - ‖S.starProjection x‖^2 := by
  have he : (R ⊓ Sᗮ).starProjection (R.starProjection x) =
      R.starProjection x - S.starProjection (R.starProjection x) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (residual_mem_inf h (R.orthogonalProjectionOnto x).property) ?_
    rw [sub_sub_cancel]
    exact orthogonal_flip (S := R ⊓ Sᗮ) inf_le_right (S.orthogonalProjectionOnto _).property
  have hh := residual_energy S (R.starProjection x)
  rw [← he,proj_sub _ inf_le_left,proj_sub _ h] at hh
  exact hh

theorem constant_norm (x : C2) : ‖constantPart x‖ = ‖⟪vacuum,x⟫_ℂ‖ := by
  rw [constantPart_apply,norm_smul,norm_vacuum,mul_one]

theorem constant_pair {y : C2} (hy : y ∈ meanZero) (x : C2) :
    ⟪constantPart x,y⟫_ℂ = 0 := by
  change ⟪vacuum,y⟫_ℂ = 0 at hy
  rw [constantPart_apply,inner_smul_left,hy,mul_zero]

namespace Model
variable (M : Model)

instance base_complete : CompleteSpace M.base := M.base_inv.complete

theorem primary_constant (x : C2) : constantPart (M.primary x) = constantPart x := by
  have hh := M.core.inner_right_of_mem_orthogonal (InputLabels.seed_constant M.D M.W)
    (Submodule.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right,sub_eq_zero] at hh
  exact congrArg (fun c : ℂ => c • vacuum) hh.symm

theorem base_proj (x : C2) : M.base.starProjection x = M.primary x - constantPart x := by
  have hz : M.primary x ∈ M.core := (M.core.orthogonalProjectionOnto x).property
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · have hh := remove_constant (M.primary x)
    rw [M.primary_constant] at hh
    exact ⟨M.core.sub_mem hz (M.core.smul_mem _ (InputLabels.seed_constant _ _)),hh⟩
  · rw [← sub_add]
    refine M.baseᗮ.add_mem (Submodule.orthogonal_le inf_le_left
      (Submodule.sub_starProjection_mem_orthogonal _)) ?_
    exact fun _ h => inner_eq_zero_symm.mp (constant_pair h.2 x)

theorem primary_energy (x : C2) :
    ‖M.primary x‖^2 = ‖constantPart x‖^2 + ‖M.base.starProjection x‖^2 := by
  have hx : M.base.starProjection x ∈ M.base := (M.base.orthogonalProjectionOnto x).property
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (constant_pair hx.2 x)
  have hh : constantPart x + M.base.starProjection x = M.primary x := by
    rw [M.base_proj,add_sub_cancel]
  rw [hh] at he
  simpa only [pow_two] using he

end Model

namespace Construction
variable (C : Construction)

instance part_complete (i : Fin 3) : CompleteSpace (C.P.part i) := (C.P.rich i).complete

def privatePart (i : Fin 3) := (C.P.part i).starProjection

theorem private_mem (i : Fin 3) (x : C2) : C.privatePart i x ∈ C.P.part i :=
  ((C.P.part i).orthogonalProjectionOnto _).property

theorem private_pair {i j : Fin 3} (h : i ≠ j) (x : C2) :
    ‖C.privatePart i x‖^2 + ‖C.privatePart j x‖^2 ≤ ‖C.M.base.starProjection x‖^2 :=
  inside_sum_bound (C.P.disjoint i j h) (C.P.sub i) (C.P.sub j) x

theorem visible_energy (i : Fin 3) (x : C2) :
    ‖C.M.sPart i x‖^2 + (‖C.M.base.starProjection x‖^2 - ‖C.privatePart i x‖^2) ≤
      ‖C.vis i x‖^2 := by
  have : CompleteSpace ↥(C.M.base ⊓ (C.P.part i)ᗮ : Submodule ℂ C2) :=
    (C.M.base_inv.inf (C.P.rich i).toInvariant.orth).complete
  have hr : C.M.base ⊓ (C.P.part i)ᗮ ≤ C.M.other C.P i :=
    inf_le_inf (C.M.base_le i) le_rfl
  have ho : C.M.side i ≤ (C.M.base ⊓ (C.P.part i)ᗮ)ᗮ :=
    le_trans inf_le_right (Submodule.orthogonal_le inf_le_left)
  have hh := inside_sum_bound ho (C.M.side_le C.P i) hr x
  rw [relative_energy (C.P.sub i)] at hh
  exact hh.trans (pow_le_pow_left₀ (norm_nonneg _) (C.other_le i x) 2)

end Construction
end OperatorPhaseRetrieval.Three

end

/-! The two passive settings together see the earlier input with lower
squared bound 1/5. This includes the scalar coordinate. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Construction
open MeasureTheory WhiteNoise
open scoped InnerProductSpace

local notation "C2" => Lp ℂ 2 normalProduct
variable (C : Construction)

def view (i : Fin 3) (g : GroupIndex) : PassiveView Signal C.M.pairSpace C2 where
  W := C.M.W
  A := clockCuts
  I := C.M.I
  B := C.M.L.activeSpace
  D := C.M.L.passiveSpace g.1 g.2
  orth := C.M.L.passive_orth _ _
  cuts := C.M.L.C.group_cut _
  P := C.M.route g
  U := (C.U i).toContinuousLinearEquiv.toContinuousLinearMap

theorem scalar_fixed (i : Fin 3) (x : C2) : constantPart (C.U i x) = constantPart x := by
  have he := (C.U i).inner_map_map vacuum x
  rw [C.vacuum_map] at he
  rw [constantPart_apply,constantPart_apply,he]

theorem earlier_energy (i : Fin 3) (g : GroupIndex) (x : C2) :
    ‖(C.view i g).earlier x‖^2 = ‖constantPart x‖^2 + ‖C.vis i x‖^2 := by
  change ‖C.M.part 0 (C.U i x) + C.vis i x‖^2 = _
  have hh : C.M.part 0 (C.U i x) = constantPart x :=
    (C.M.I.past_zero _).trans (C.scalar_fixed i x)
  have he : C.vis i x ∈ C.M.visible :=
    (C.M.visible.orthogonalProjectionOnto _).property
  have hz : C.vis i x ∈ meanZero :=
    (C.M.W.deterministic clockCuts).space_centered ((C.M.W.active_le _) he)
  rw [hh,norm_add_sq (𝕜 := ℂ),constant_pair hz,map_zero,mul_zero,add_zero]

theorem earlier_frame {i j : Fin 3} (h : i ≠ j) (g : GroupIndex) (x : C2) :
    (1/5:ℝ) * ‖x‖^2 ≤ ‖(C.view i g).earlier x‖^2 + ‖(C.view j g).earlier x‖^2 := by
  rw [C.earlier_energy,C.earlier_energy]
  linarith only [C.visible_energy i x,C.visible_energy j x,C.M.double_frame h x,
    C.M.primary_energy x,C.private_pair h x,sq_nonneg ‖constantPart x‖,
    sq_nonneg ‖C.M.base.starProjection x‖]

def personal (i : Fin 3) : C2 →ₗ[ℂ] C2 :=
  (constantPart + C.privatePart i).toLinearMap

theorem personal_norm (i : Fin 3) (x : C2) :
    ‖C.personal i x‖^2 = ‖constantPart x‖^2 + ‖C.privatePart i x‖^2 := by
  change ‖constantPart x + C.privatePart i x‖^2 = _
  have hh := (C.P.rich i).centered (C.private_mem i x)
  rw [norm_add_sq (𝕜 := ℂ),constant_pair hh,map_zero,mul_zero,add_zero]

theorem personal_bound {j i : Fin 3} (h : j ≠ i) (x : C2) :
    ‖C.personal j x‖ ≤ lowSize C.M.W (C.U i x) := by
  have hp := projection_le (C.M.private_other C.P i h) x
  refine (norm_add_le (constantPart x) (C.privatePart j x)).trans (add_le_add ?_
    (hp.trans ((C.other_le i x).trans (C.vis_le i x))))
  exact (congrArg norm (C.scalar_fixed i x).symm).trans_le (constant_norm _).le

theorem side_bound (i : Fin 3) (g : GroupIndex) (x : C2) :
    ‖C.M.Srow i g x‖ ≤ lowSize C.M.W (C.U i x) :=
  (C.Srow_le _ _ _).trans (le_add_of_nonneg_left (norm_nonneg _))

end OperatorPhaseRetrieval.Three.Construction

end
