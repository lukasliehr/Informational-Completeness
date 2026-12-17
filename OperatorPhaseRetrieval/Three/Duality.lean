import OperatorPhaseRetrieval.Three.Active
import OperatorPhaseRetrieval.Three.Geometry

/-! On equal columns the dual norm is twice the real area. A rotation on
the generated complex span suffices, even when the complex Gram is singular. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem quarter_turn {x y : E} (hn : ‖x‖ = ‖y‖) (hr : (⟪x,y⟫_ℂ).re = 0) :
    ∃ C : Contraction E E, C.map x = -y ∧ C.map y = x := by
  let a : Bool → E := fun i => if i then y else x
  let b : Bool → E := fun i => if i then x else -y
  have he : ⟪x,y⟫_ℂ = -⟪y,x⟫_ℂ := by
    conv => rhs; rw [← inner_conj_symm]
    generalize ⟪x,y⟫_ℂ = z at hr ⊢
    apply Complex.ext <;> simp [hr]
  have hg (i j : Bool) : ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ := by
    cases i <;> cases j <;> simp [a,b,inner_self_eq_norm_sq_to_K,hn,he]
  obtain ⟨C,hC⟩ := contract_of_gram a b hg
  exact ⟨C,hC false,hC true⟩

omit [CompleteSpace E] in
theorem test_rescale (x y : E) (a b : ℝ) (C : Contraction E E) :
    determinantTest ((a:ℂ) • x) ((b:ℂ) • y) ((a:ℂ) • x) ((b:ℂ) • y) C =
      ((a:ℂ)*b) * determinantTest x y x y C := by
  simp only [determinantTest,map_smul,inner_smul_left,inner_smul_right]
  simp
  ring

theorem dual_orthogonal {x y : E} (hr : (⟪x,y⟫_ℂ).re = 0) :
    dual x y x y = 2 * ‖x‖ * ‖y‖ := by
  apply le_antisymm
  · exact (dual_upper x y x y).trans_eq (by ring)
  by_cases h : ‖x‖ * ‖y‖ = 0
  · rw [mul_assoc,h,mul_zero]
    exact dual_nonneg _ _ _ _
  let u := (‖y‖:ℂ) • x
  let v := (‖x‖:ℂ) • y
  have hu : ‖u‖ = ‖x‖ * ‖y‖ := by simp [u,norm_smul,mul_comm]
  have hv : ‖v‖ = ‖x‖ * ‖y‖ := by simp [v,norm_smul]
  have ho : (⟪u,v⟫_ℂ).re = 0 := by
    unfold u v
    rw [inner_smul_left,inner_smul_right]
    simp [hr]
  obtain ⟨C,h₁,h₂⟩ := quarter_turn (hu.trans hv.symm) ho
  have he : ‖determinantTest u v u v C‖ = 2 * (‖x‖*‖y‖)^2 := by
    rw [determinantTest,h₁,h₂,inner_neg_right,sub_neg_eq_add,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hu,hv,← two_mul,norm_mul,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (by positivity)]
    norm_num
  have hs : ‖x‖*‖y‖ * ‖determinantTest x y x y C‖ = 2 * (‖x‖*‖y‖)^2 := by
    unfold u v at he
    rw [test_rescale,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _),mul_comm ‖y‖] at he
    exact he
  refine le_trans ?_ (le_dual x y x y C)
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))).mp (by
    rw [hs]; exact le_of_eq (by ring))

theorem dual_self (x y : E) : dual x y x y = 2 * area x y := by
  by_cases hx : x = 0
  · subst x
    rw [show area (0:E) y = 0 by simp [area],mul_zero]
    exact le_antisymm ((dual_upper _ _ _ _).trans (by simp)) (dual_nonneg _ _ _ _)
  let a := ⟪x,y⟫_ℝ / ‖x‖^2
  let v := y - (a:ℂ) • x
  have he : v = (-a) • x + (1:ℝ) • y := by
    rw [one_smul,neg_smul,add_comm]
    unfold v
    rw [Complex.coe_smul,sub_eq_add_neg]
  have ho : ⟪x,v⟫_ℝ = 0 := by
    rw [he,inner_add_right,real_inner_smul_right,one_smul,real_inner_self_eq_norm_sq]
    dsimp [a]
    field_simp [norm_ne_zero_iff.mpr hx]
    ring
  have h₁ : area x v = area x y := by
    have h := area_change x y 1 0 (-a) 1
    rw [he]
    simpa using h
  have h₂ : area x v = ‖x‖ * ‖v‖ := by
    unfold area
    rw [ho,zero_pow (by decide : 2 ≠ 0),sub_zero,← mul_pow,Real.sqrt_sq (by positivity)]
  rw [← dual_shear x y x y a,← h₁,h₂,← mul_assoc]
  exact dual_orthogonal ho

end OperatorPhaseRetrieval.Three

end

/-! Continuity of the two-pair supremum and the rank-one formula. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Filter Topology
open scoped InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem dual_difference (x y u t : E) (v w a b : F) :
    |dual x y v w - dual u t a b| ≤
      (‖v‖*‖y-t‖ + ‖w‖*‖x-u‖) + (‖v-a‖*‖t‖ + ‖w-b‖*‖u‖) := by
  let d := (‖v‖*‖y-t‖ + ‖w‖*‖x-u‖) + (‖v-a‖*‖t‖ + ‖w-b‖*‖u‖)
  have he (C : Contraction E F) :
      ‖determinantTest x y v w C - determinantTest u t a b C‖ ≤ d := by
    have hh : determinantTest x y v w C - determinantTest u t a b C =
        determinantTest (x-u) (y-t) v w C + determinantTest u t (v-a) (w-b) C := by
      simp only [determinantTest,map_sub,inner_sub_left,inner_sub_right]
      ring
    rw [hh]
    exact (norm_add_le _ _).trans (add_le_add (determinant_bound ..) (determinant_bound ..))
  change |dual x y v w - dual u t a b| ≤ d
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    apply dual_le
    intro C
    have hh := (norm_sub_norm_le _ _).trans (he C)
    linarith [le_dual u t a b C]
  · rw [sub_le_iff_le_add]
    apply dual_le
    intro C
    have hh := he C
    rw [norm_sub_rev] at hh
    linarith [(norm_sub_norm_le _ _).trans hh,le_dual x y v w C]

theorem dual_limit {ι : Type*} {l : Filter ι} {x y : ι → E} {v w : ι → F}
    {u t : E} {a b : F} (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 t))
    (hv : Tendsto v l (𝓝 a)) (hw : Tendsto w l (𝓝 b)) :
    Tendsto (fun i => dual (x i) (y i) (v i) (w i)) l (𝓝 (dual u t a b)) := by
  have hd := ((hv.norm.mul (hy.sub_const t).norm).add
      (hw.norm.mul (hx.sub_const u).norm)).add
    (((hv.sub_const a).norm.mul_const ‖t‖).add ((hw.sub_const b).norm.mul_const ‖u‖))
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun i => dist_nonneg) _ hd
  intro i
  rw [Real.dist_eq]
  exact dual_difference _ _ _ _ _ _ _ _

theorem dual_outer [CompleteSpace E] [CompleteSpace F] (x : E) (y : F) :
    dual 0 x y 0 = ‖y‖ * ‖x‖ := by
  apply le_antisymm
  · simpa using dual_upper (0:E) x y (0:F)
  by_cases hx : x = 0
  · subst x; simpa using dual_nonneg (0:E) (0:E) y (0:F)
  by_cases hy : y = 0
  · subst y; simpa using dual_nonneg (0:E) x (0:F) (0:F)
  let a := (‖x‖ / ‖y‖ : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hn : ‖(a:ℂ) • y‖ = ‖x‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)
  obtain ⟨C,hC⟩ := contract_of_gram (fun _ : Unit => x) (fun _ => (a:ℂ) • y)
    (by intro i j; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,hn])
  refine le_trans ?_ (le_dual _ _ _ _ C)
  rw [determinantTest,inner_zero_left,sub_zero,hC (),inner_smul_right,
    inner_self_eq_norm_sq_to_K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  unfold a
  exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr hy])

end OperatorPhaseRetrieval.Three

end

/-! Simultaneous testing of the two opposite sign blocks. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

namespace Contraction
structure Opposite (P Q : Contraction E F) : Prop where
  range : ∀ x y, ⟪P.map x,Q.map y⟫_ℂ = 0
  energy : ∀ x, ‖P.map x‖^2 + ‖Q.map x‖^2 ≤ ‖x‖^2

variable {P Q : Contraction E F}

def Opposite.join (h : P.Opposite Q) {z : ℂ} (hz : ‖z‖ ≤ 1) : Contraction E F where
  map := P.map + z • Q.map
  bound := by
    intro x
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖P.map x + z • Q.map x‖^2 ≤ ‖x‖^2
    rw [norm_add_sq (𝕜 := ℂ),
      inner_smul_right,h.range,mul_zero,map_zero,mul_zero,add_zero,norm_smul]
    exact (add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) hz) 2)).trans (h.energy x)

def liftLeft (P : Contraction E F) (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] :=
  P.compHT (Contraction.ident G)

theorem lift_tens (P : Contraction E F) (x : E) (y : G) :
    (P.liftLeft G).map (tens x y) = tens (P.map x) y :=
  compHT_tens _ _ _ _

theorem Opposite.join_lift (h : P.Opposite Q) {z : ℂ} (hz : ‖z‖ ≤ 1) (u : HT E G) :
    ((h.join hz).liftLeft G).map u =
      (P.liftLeft G).map u + z • (Q.liftLeft G).map u := by
  refine HT.induction (p := fun u => ((h.join hz).liftLeft G).map u =
    (P.liftLeft G).map u + z • (Q.liftLeft G).map u)
    u (isClosed_eq ((h.join hz).liftLeft G).map.continuous
      ((P.liftLeft G).map.continuous.add ((Q.liftLeft G).map.continuous.const_smul z))) ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb,smul_add]
    abel
  · intro x y
    rw [lift_tens,lift_tens,lift_tens]
    change tens (P.map x + z • Q.map x) y = _
    rw [tens,TensorProduct.add_tmul,← TensorProduct.smul_tmul',Completion.coe_add,
      Completion.coe_smul]
    rfl

theorem scalar_align (a b : ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ‖a+z*b‖ = ‖a‖+‖b‖ := by
  by_cases ha : a = 0
  · exact ⟨1,by simp,by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1,by simp,by simp [hb]⟩
  let c : ℝ := ‖b‖ / ‖a‖
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * ‖a‖ = ‖b‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)
  refine ⟨c * a / b, ?_, ?_⟩
  · rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,he,
      div_self (norm_ne_zero_iff.mpr hb)]
  · rw [div_mul_cancel₀ _ hb,← one_add_mul,norm_mul,← Complex.ofReal_one,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      add_mul,one_mul,he]

theorem Opposite.dual_estimate (h : P.Opposite Q) (x y : HT E G) (v w : HT F G) :
    ‖determinantTest x y v w (P.liftLeft G)‖ +
      ‖determinantTest x y v w (Q.liftLeft G)‖ ≤ dual x y v w := by
  obtain ⟨z,hz,he⟩ := scalar_align (determinantTest x y v w (P.liftLeft G))
    (determinantTest x y v w (Q.liftLeft G))
  rw [← he]
  refine le_trans (le_of_eq ?_) (le_dual x y v w ((h.join hz).liftLeft G))
  simp only [determinantTest,h.join_lift,inner_add_right,inner_smul_right]
  congr 1
  ring

end Contraction
end OperatorPhaseRetrieval.Three

end

/-! Scalar estimate for the two opposite signs. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

theorem scalar_corner {a b c d : ℂ} {e : ℝ} (h : ‖(a+c) - star (b+d)‖ ≤ e) :
    ‖a‖ ≤ ‖b‖ + (‖c‖ + ‖d‖) + e := by
  have he := (norm_sub_norm_le _ _).trans h
  rw [norm_star] at he
  have hf := norm_sub_norm_le a (-c)
  rw [norm_neg,sub_neg_eq_add] at hf
  linarith [norm_add_le b d]

end OperatorPhaseRetrieval.Three

end

/-! Scalar matrix entries of the two-column form. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise UniformSpace
open scoped InnerProductSpace TensorProduct ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
local notation "Z2" => HT C2 C2

theorem contract_add_left (x y : C2) (z : Z2) :
    contract (x+y) z = contract x z + contract y z := by
  apply ext_inner_left ℂ
  intro u
  rw [contract_inner,inner_add_right,contract_inner,contract_inner]
  simp only [tens,TensorProduct.add_tmul,Completion.coe_add,inner_add_left]

theorem contract_smul_left (c : ℂ) (x : C2) (z : Z2) :
    contract (c • x) z = conj c • contract x z := by
  apply ext_inner_left ℂ
  intro u
  rw [contract_inner,inner_smul_right,contract_inner,tens,
    ← TensorProduct.smul_tmul',Completion.coe_smul,inner_smul_left]
  rfl

def form (x y f g : Z2) (a b : C2) :=
  ⟪contract b f,contract a y⟫_ℂ - ⟪contract b g,contract a x⟫_ℂ

theorem form_add_left (x y f g : Z2) (a b c : C2) :
    form x y f g (a+b) c = form x y f g a c + form x y f g b c := by
  simp only [form,contract_add_left,inner_add_right]
  ring

theorem form_add_right (x y f g : Z2) (a b c : C2) :
    form x y f g a (b+c) = form x y f g a b + form x y f g a c := by
  simp only [form,contract_add_left,inner_add_left]
  ring

theorem form_smul_left (x y f g : Z2) (a b : C2) (c : ℂ) :
    form x y f g (c • a) b = conj c * form x y f g a b := by
  simp only [form,contract_smul_left,inner_smul_right,mul_sub]

theorem form_smul_right (x y f g : Z2) (a b : C2) (c : ℂ) :
    form x y f g a (c • b) = c * form x y f g a b := by
  simp only [form,contract_smul_left,inner_smul_left,starRingEnd_self_apply,mul_sub]

theorem form_bar (x y f g : Z2) (a b c d : C2)
    (ha : bar a = a) (hb : bar b = b) (hc : bar c = c) (hd : bar d = d) :
    let z := a + Complex.I • b
    let w := c + Complex.I • d
    let F := form x y f g
    F z w - conj (F (bar z) (bar w)) =
      (2:ℂ) * (↑(F b c).im - ↑(F a d).im) +
      (2:ℂ) * Complex.I * (↑(F a c).im + ↑(F b d).im) := by
  dsimp only
  simp only [map_add,bar_smul,ha,hb,hc,hd,form_add_left,form_add_right,form_smul_left,
    form_smul_right,Complex.conj_I,map_neg,neg_neg]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

namespace Construction
variable (C : Construction) (i : Fin 3) (r : Bool)
def array (x : C2) := tens (C.Q i r x + C.N i r x) vacuum + C.stochastic i r x

theorem contract_array (k : Bool) (x : C2) (h : Signal) :
    contract ((C.M.L.mode C.M.W (r,k)).vector h) (C.array i r x) =
      C.probe i (C.M.L.active (r,k) h) x := by
  rw [array,map_add,contract_tens]
  exact (C.active_formula i r k x h).symm

def entry (x y f g a b : C2) :=
  form (C.array i r x) (C.array i r y) (C.array i r f) (C.array i r g) a b

theorem entry_real (k l : Bool) (x y f g : C2) (h w : Signal) :
    (C.entry i r x y f g ((C.M.L.mode C.M.W (r,k)).vector h)
      ((C.M.L.mode C.M.W (r,l)).vector w)).im =
      cellMoment C i (r,k) h (C.M.L.active (r,l) w) x y f g := by
  rw [entry,form,C.contract_array,C.contract_array,C.contract_array,C.contract_array]
  rfl

end Construction
end OperatorPhaseRetrieval.Three

end

/-! A rank-at-most-two projection with two bounded test directions even in
the degenerate cases. The directions depend on the high pair only. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def unitVec (x : E) := ((‖x‖:ℂ)⁻¹) • x

theorem unitVec_le (x : E) : ‖unitVec x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,unitVec]
  · rw [unitVec,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem single_project (x z : E) :
    (ℂ ∙ x).starProjection z = ⟪unitVec x,z⟫_ℂ • unitVec x := by
  rw [Submodule.starProjection_singleton,unitVec,inner_smul_left,map_inv₀,Complex.conj_ofReal,
    smul_smul,RCLike.ofReal_pow]
  congr 1
  change ⟪x,z⟫_ℂ / ((‖x‖:ℂ)^2) = _
  rw [div_eq_mul_inv,← inv_pow]
  ring

def secondVec (x y : E) := y - (ℂ ∙ x).starProjection y

def twoProject (x y : E) := (ℂ ∙ x).starProjection + (ℂ ∙ secondVec x y).starProjection

theorem twoProject_apply (x y z : E) :
    twoProject x y z = ⟪unitVec x,z⟫_ℂ • unitVec x +
      ⟪unitVec (secondVec x y),z⟫_ℂ • unitVec (secondVec x y) := by
  simp only [twoProject,add_apply,single_project]

theorem secondVec_orth (x y : E) : (ℂ ∙ secondVec x y) ≤ (ℂ ∙ x)ᗮ :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.sub_starProjection_mem_orthogonal y))

theorem twoProject_bound (x y z : E) : ‖twoProject x y z‖ ≤ ‖z‖ := by
  have hh := secondVec_orth x y
  let S := ℂ ∙ x
  let R := ℂ ∙ secondVec x y
  have he : ⟪S.starProjection z,R.starProjection z⟫_ℂ = 0 :=
    S.inner_right_of_mem_orthogonal (S.orthogonalProjectionOnto z).property
      (hh (R.orthogonalProjectionOnto z).property)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖S.starProjection z + R.starProjection z‖^2 ≤ _
  rw [norm_add_sq (𝕜 := ℂ),he,map_zero,mul_zero,add_zero,add_comm]
  exact orthogonal_sum_bound hh z

theorem twoProject_fixes (x y : E) :
    twoProject x y x = x ∧ twoProject x y y = y := by
  let S := ℂ ∙ x
  let R := ℂ ∙ secondVec x y
  have hh : S ≤ Rᗮ := S.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le (secondVec_orth x y))
  have hx : x ∈ S := Submodule.mem_span_singleton_self x
  have hy : y - S.starProjection y ∈ R := Submodule.mem_span_singleton_self _
  have he := Submodule.starProjection_eq_self_iff.mpr hy
  rw [map_sub,R.starProjection_apply_eq_zero_iff.mpr (hh (show S.starProjection y ∈ S from (S.orthogonalProjectionOnto y).property)),
    sub_zero] at he
  change S.starProjection x + R.starProjection x = x ∧ S.starProjection y + R.starProjection y = y
  rw [Submodule.starProjection_eq_self_iff.mpr hx,R.starProjection_apply_eq_zero_iff.mpr
    (hh hx),he,add_zero,add_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem pair_in {S : Submodule ℂ E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    unitVec x ∈ S ∧ unitVec (secondVec x y) ∈ S :=
  ⟨S.smul_mem _ hx,S.smul_mem _ (S.sub_mem hy
    ((show (ℂ ∙ x) ≤ S from Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) ((ℂ ∙ x).orthogonalProjectionOnto y).property))⟩

end OperatorPhaseRetrieval.Three

end

/-! Expanding a rank-at-most-two contraction on the label tensor factor. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise UniformSpace
open scoped InnerProductSpace TensorProduct
local notation "C2" => Lp ℂ 2 normalProduct
local notation "Z2" => HT C2 C2

def RankTest (P : Contraction C2 C2) (a b u v : C2) : Prop :=
  ∀ z, P.map z = ⟪a,z⟫_ℂ • u + ⟪b,z⟫_ℂ • v

variable {P : Contraction C2 C2} {a b u v : C2}

theorem RankTest.lift (h : RankTest P a b u v) (z : Z2) :
    (P.liftLeft C2).map z = tens u (contract a z) + tens v (contract b z) := by
  let L : Z2 →L[ℂ] Z2 :=
    (insertLeft u).comp (contract a) + (insertLeft v).comp (contract b)
  change _ = L z
  refine HT.induction (p := fun z => (P.liftLeft C2).map z = L z) z
    (isClosed_eq (P.liftLeft C2).map.continuous L.continuous) ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro x y
    change (P.liftLeft C2).map (tens x y) =
      tens u (contract a (tens x y)) + tens v (contract b (tens x y))
    rw [Contraction.lift_tens,h x,contract_tens,contract_tens]
    simp only [tens,TensorProduct.add_tmul,TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul',Completion.coe_add,Completion.coe_smul]

theorem RankTest.entry (h : RankTest P a b u v) (x y : Z2) :
    ⟪x,(P.liftLeft C2).map y⟫_ℂ =
      ⟪contract u x,contract a y⟫_ℂ + ⟪contract v x,contract b y⟫_ℂ := by
  rw [h.lift,inner_add_right]
  have he (z w : C2) : ⟪x,tens z w⟫_ℂ = ⟪contract z x,w⟫_ℂ := by
    rw [← inner_conj_symm,← contract_inner,inner_conj_symm]
  rw [he,he]

theorem RankTest.formula (h : RankTest P a b u v) (x y f g : Z2) :
    determinantTest x y f g (P.liftLeft C2) =
      form x y f g a u + form x y f g b v := by
  rw [determinantTest,h.entry,h.entry,form,form]
  ring

end OperatorPhaseRetrieval.Three

end

/-! The complex corner test is obtained by expanding in two real quadratures.
The low direction may depend on the high direction and on the earlier index. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct

variable {C : Construction} {B D : Batch C} {x y : Stage → C2}
variable (H : Batch.Comparison B D x y) (hx : Local B x) (hy : Local B y)
    (i : Fin 3) (r : Bool)

def rowEntry (D : Batch C) (x y : Stage → C2) (i : Fin 3) (r : Bool)
    (z : PairStage) (a b : C2) :=
  C.entry i r (x z.2) (y z.2) (D.x (earlyIndex z)) (D.y (earlyIndex z)) a b

def UnitBound {ι : Type*} {E : Type*} [NormedAddCommGroup E] (u : ι → E) := ∀ j, ‖u j‖ ≤ 1

include H hx hy in
theorem entry_channel (k l : Bool) {u : Stage → Signal} {v : PairStage → Signal}
    (hu : UnitBound u) (hv : UnitBound v) :
    Tendsto (fun z : PairStage => (rowEntry D x y i r z ((C.M.L.mode C.M.W (r,k)).vector (u z.2))
      ((C.M.L.mode C.M.W (r,l)).vector (v z))).im) both (𝓝 0) := by
  simp only [rowEntry,C.entry_real]
  refine H.test hx hy (i,r,k) u (fun z => C.M.L.active (r,l) (v z)) hu (L := 1) ?_
  intro z
  rw [LabelSystem.active,LinearIsometry.norm_map]
  exact hv _

include H hx hy in
theorem entry_axis {a b : Stage → Signal} {c d : PairStage → Signal}
    (ha : UnitBound a) (hb : UnitBound b) (hc : UnitBound c) (hd : UnitBound d) :
    Tendsto (fun z : PairStage => (rowEntry D x y i r z (C.M.axis r (a z.2) (b z.2))
      (C.M.axis r (c z) (d z))).im) both (𝓝 0) := by
  have he := ((entry_channel H hx hy i r false false ha hc).add
    (entry_channel H hx hy i r true false hb hc)).add
    ((entry_channel H hx hy i r false true ha hd).add
    (entry_channel H hx hy i r true true hb hd))
  have eq (s t : Signal) : C.M.axis r s t = (C.M.L.mode C.M.W (r,false)).vector s +
      (C.M.L.mode C.M.W (r,true)).vector t := C.M.axis_add r _ _
  simp only [rowEntry,Construction.entry,eq,form_add_left,form_add_right,Complex.add_im]
  simpa only [rowEntry,Construction.entry,zero_add] using he

theorem uniform_quadratures {ι : Type*} {M : Model} {r : Bool} (z : ι → C2)
    (hz : ∀ i, z i ∈ M.positive r) (hu : UnitBound z) :
    ∃ a b c d : ι → Signal, (∀ i, z i = M.axis r (a i) (b i) +
      Complex.I • M.axis r (c i) (d i)) ∧ UnitBound a ∧ UnitBound b ∧ UnitBound c ∧ UnitBound d := by
  choose a b c d he ha hb hc hd using fun i => M.quadratures r (hz i)
  exact ⟨a,b,c,d,he,fun i => (ha i).trans (hu i),fun i => (hb i).trans (hu i),
    fun i => (hc i).trans (hu i),fun i => (hd i).trans (hu i)⟩

theorem complex_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ} (h : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => (f i:ℂ)) l (𝓝 0) := by
  simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h

include H hx hy in
theorem entry_limit (u : Stage → C2) (v : PairStage → C2)
    (hu : ∀ j, u j ∈ C.M.positive r) (hv : ∀ j, v j ∈ C.M.positive r)
    (ha : UnitBound u) (hb : UnitBound v) :
    Tendsto (fun z : PairStage =>
      rowEntry D x y i r z (u z.2) (v z) -
        conj (rowEntry D x y i r z (bar (u z.2)) (bar (v z)))) both (𝓝 0) := by
  obtain ⟨p,q,s,t,he,hp,hq,hs,ht⟩ := uniform_quadratures u hu ha
  obtain ⟨a,b,c,d,hf,h₁,h₂,h₃,h₄⟩ := uniform_quadratures v hv hb
  have hL := ((complex_zero (entry_axis H hx hy i r hs ht h₁ h₂)).sub
    (complex_zero (entry_axis H hx hy i r hp hq h₃ h₄))).const_mul (2:ℂ)
  have hR := ((complex_zero (entry_axis H hx hy i r hp hq h₁ h₂)).add
    (complex_zero (entry_axis H hx hy i r hs ht h₃ h₄))).const_mul ((2:ℂ)*Complex.I)
  have hh := hL.add hR
  simp only [sub_zero,add_zero,mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [he,hf]
  exact (form_bar _ _ _ _ _ _ _ _ (C.M.axis_bar r _ _) (C.M.axis_bar r _ _)
    (C.M.axis_bar r _ _) (C.M.axis_bar r _ _)).symm

end OperatorPhaseRetrieval.Three

end

/-! Separating the deterministic and centered contributions in the two
signs. The mixed products vanish exactly. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct
local notation "Z2" => HT C2 C2

namespace Construction
variable (C : Construction) (i : Fin 3) (r : Bool)

theorem mean_contract (x z : C2) : ⟪vacuum,contract z (C.stochastic i r x)⟫_ℂ = 0 := by
  let L := (innerSL ℂ vacuum).comp ((contract z).comp (C.centeredMap i r).map)
  apply Total.eq_maps (generator_total C.M.entry) L 0 _ (C.M.u (i,r) x)
  intro w
  let p := C.M.L.place i (i,r,w.index.1) w.index.2
  have he : p.active = true := by simp [p,LabelSystem.place]
  change ⟪vacuum,contract z (C.M.I.coeff (C.own i r (C.M.basisEntry w)))⟫_ℂ = 0
  rw [C.own_entry,Letters.act,C.M.I.coeff_word,contract_tens,inner_smul_right]
  change _ * ⟪vacuum,p.prev C.M.W (C.U i w.past)⟫_ℂ = 0
  rw [Letters.prev,if_pos he,C.M.W.word_centered,mul_zero]

theorem contracted_entry (u v x y : C2) :
    ⟪contract u (C.array i r x),contract v (C.array i r y)⟫_ℂ =
    ⟪C.Q i r x+C.N i r x,⟪v,C.Q i r y+C.N i r y⟫_ℂ • u⟫_ℂ +
    ⟪contract u (C.stochastic i r x),contract v (C.stochastic i r y)⟫_ℂ := by
  simp only [array,map_add,contract_tens,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,C.mean_contract,inner_eq_zero_symm.mp (C.mean_contract i r x u),
    vacuum_inner,inner_conj_symm]
  ring

theorem det_split {P : Contraction C2 C2} {a b u v : C2} (h : RankTest P a b u v)
    (x y f g : C2) :
    determinantTest (C.array i r x) (C.array i r y) (C.array i r f) (C.array i r g)
        (P.liftLeft C2) =
      determinantTest (C.Q i r x+C.N i r x) (C.Q i r y+C.N i r y)
        (C.Q i r f+C.N i r f) (C.Q i r g+C.N i r g) P +
      determinantTest (C.stochastic i r x) (C.stochastic i r y) (C.stochastic i r f)
        (C.stochastic i r g) (P.liftLeft C2) := by
  rw [h.formula,h.formula]
  unfold RankTest at h
  simp only [form,C.contracted_entry,determinantTest,h,inner_add_right]
  ring

end Construction
end OperatorPhaseRetrieval.Three

end

/-! The two opposite tests are the compression to the positive span and
the conjugate compression. Their initial directions use the high pair only. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct

def Contraction.conjugate (P : Contraction C2 C2) : Contraction C2 C2 where
  map := LinearMap.mkContinuous
    {toFun := fun x => bar (P.map (bar x))
     map_add' := by intro x y; rw [map_add,map_add,map_add]
     map_smul' := by
       intro c x; rw [bar_smul,map_smul,bar_smul,starRingEnd_self_apply,RingHom.id_apply]}
    1 (fun x => by
      change ‖bar (P.map (bar x))‖ ≤ _
      rw [bar_norm,one_mul]
      exact (P.bound _).trans_eq (bar_norm _))
  bound x := (bar_norm _).trans_le ((P.bound _).trans_eq (bar_norm _))

theorem RankTest.conjugate {P : Contraction C2 C2} {a b u v : C2}
    (h : RankTest P a b u v) : RankTest P.conjugate (bar a) (bar b) (bar u) (bar v) := by
  intro z
  change bar (P.map (bar z)) = _
  rw [h,map_add,bar_smul,bar_smul,← bar_inner,← bar_inner,bar_bar]

namespace Model
variable (M : Model) (r : Bool)
def projectOut (P : Contraction C2 C2) := (M.positive r).starProjection.comp P.map

theorem projectOut_le (P : Contraction C2 C2) (z : C2) :
    ‖M.projectOut r P z‖ ≤ ‖z‖ :=
  ((M.positive r).norm_starProjection_apply_le _).trans (P.bound _)

theorem projectOut_mem (P : Contraction C2 C2) (z : C2) :
    M.projectOut r P z ∈ M.positive r := M.plus_mem _ _

def compress (P : Contraction C2 C2) (x y : C2) : Contraction C2 C2 where
  map := (M.projectOut r P).comp ((twoProject x y).comp (M.positive r).starProjection)
  bound z := (M.projectOut_le r P (twoProject x y ((M.positive r).starProjection z))).trans
    ((twoProject_bound x y ((M.positive r).starProjection z)).trans ((M.positive r).norm_starProjection_apply_le z))

theorem compress_rank (P : Contraction C2 C2) {x y : C2}
    (hx : x ∈ M.positive r) (hy : y ∈ M.positive r) :
    RankTest (M.compress r P x y) (unitVec x) (unitVec (secondVec x y))
      (M.projectOut r P (unitVec x)) (M.projectOut r P (unitVec (secondVec x y))) := by
  intro z
  change M.projectOut r P (twoProject x y ((M.positive r).starProjection z)) = _
  rw [twoProject_apply,← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (pair_in hx hy).1,
    Submodule.starProjection_eq_self_iff.mpr (pair_in hx hy).2,map_add,map_smul,map_smul]

theorem compress_test (P : Contraction C2 C2) {x y u v : C2}
    (hx : x ∈ M.positive r) (hy : y ∈ M.positive r)
    (hu : u ∈ M.positive r) (hv : v ∈ M.positive r) :
    determinantTest x y u v (M.compress r P x y) = determinantTest x y u v P := by
  simp only [determinantTest,compress,projectOut,ContinuousLinearMap.comp_apply]
  rw [Submodule.starProjection_eq_self_iff.mpr hx,Submodule.starProjection_eq_self_iff.mpr hy,
    (twoProject_fixes _ _).1,(twoProject_fixes _ _).2,
    ← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hu,
    Submodule.starProjection_eq_self_iff.mpr hv]

theorem bar_projection (z : C2) : M.plus r (bar z) = bar (M.minus r z) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact M.bar_neg r (M.minus_mem _ _)
  intro x hx
  rw [← map_sub,← bar_bar x,bar_inner]
  rw [Submodule.starProjection_inner_eq_zero z _ (M.bar_pos _ hx),map_zero]

theorem compress_opposite (P : Contraction C2 C2) (x y : C2) :
    (M.compress r P x y).Opposite (M.compress r P x y).conjugate := by
  let L := M.compress r P x y
  have hm (z) : L.map z ∈ M.positive r := M.projectOut_mem r P (twoProject x y (M.plus r z))
  have hn (z) : ‖L.map z‖ ≤ ‖M.plus r z‖ :=
    (M.projectOut_le r P (twoProject x y (M.plus r z))).trans (twoProject_bound _ _ _)
  constructor
  · exact fun a b => M.pos_neg r (hm a) (M.bar_pos _ (hm (bar b)))
  · intro z
    have hh : ‖L.conjugate.map z‖ ≤ ‖M.minus r z‖ := by
      change ‖bar (L.map (bar z))‖ ≤ _
      rw [bar_norm]
      refine (hn (bar z)).trans_eq ?_
      rw [M.bar_projection,bar_norm]
    have he := M.L.circular_orth M.W (by simp : ¬ (r=r ∧ true=false))
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hn z) 2)
      (pow_le_pow_left₀ (norm_nonneg _) hh 2)).trans (orthogonal_sum_bound he z)

end Model
end OperatorPhaseRetrieval.Three

end

/-! A single contraction detects at least half the excess over the two
competing terms. Its initial directions are fixed by the high pair. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct

theorem RankTest.drop {P : Contraction C2 C2} {a b u v : C2}
    (h : RankTest P a b u v) (S : Submodule ℂ C2)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    {x y f g : C2} (hx : x ∈ Sᗮ) (hy : y ∈ Sᗮ) (hf : f ∈ Sᗮ) (hg : g ∈ Sᗮ)
    (x' y' f' g' : C2) :
    determinantTest (x+x') (y+y') (f+f') (g+g') P = determinantTest x' y' f' g' P := by
  have he {t : C2} (ht : t ∈ Sᗮ) : P.map t = 0 := by
    rw [h,ht _ ha,ht _ hb,zero_smul,zero_smul,zero_add]
  have hm (t : C2) : P.map t ∈ S := by
    rw [h]
    exact S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hv)
  rw [determinantTest,determinantTest,map_add,map_add,he hx,he hy,zero_add,zero_add,
    inner_add_left,inner_add_left,S.inner_left_of_mem_orthogonal (hm _) hf,
    S.inner_left_of_mem_orthogonal (hm _) hg,zero_add,zero_add]

theorem half_excess (x y f g : C2) (c : ℝ) (e : Contraction C2 C2 → ℝ)
    (he : ∀ P, 0 ≤ e P) (h : ∀ P, ‖determinantTest x y f g P‖ ≤ c + e P) :
    ∃ P, dual x y f g ≤ c + 2 * e P := by
  by_contra! hh
  have hk : dual x y f g ≤ (c + dual x y f g)/2 := by
    apply dual_le
    intro P
    linarith [hh P,h P]
  linarith [hh default,he default]

namespace Construction
variable (C : Construction) (i : Fin 3) (r : Bool)
variable (x y f g : C2)

def diffEntry (a u : C2) :=
  C.entry i r x y f g a u - conj (C.entry i r x y f g (bar a) (bar u))

theorem sign_test {P : Contraction C2 C2} {a b u v : C2} (h : RankTest P a b u v)
    (ho : P.Opposite P.conjugate)
    (ha : a ∈ C.M.positive r) (hb : b ∈ C.M.positive r)
    (hu : u ∈ C.M.positive r) (hv : v ∈ C.M.positive r) :
    ‖determinantTest (C.Q i r x) (C.Q i r y) (C.Q i r f) (C.Q i r g) P‖ ≤
      dual (C.N i r x) (C.N i r y) (C.N i r f) (C.N i r g) +
        dual (C.M.u (i,r) x) (C.M.u (i,r) y) (C.M.u (i,r) f) (C.M.u (i,r) g) +
        ‖C.diffEntry i r x y f g a u + C.diffEntry i r x y f g b v‖ := by
  have h₁ := C.det_split i r h x y f g
  have h₂ := C.det_split i r h.conjugate x y f g
  have hn (t) : C.N i r t ∈ (C.M.positive r)ᗮ :=
    C.M.L.circular_orth C.M.W (by simp : ¬ (r=r ∧ false=true)) (C.M.minus_mem r _)
  have hp (t) : C.Q i r t ∈ (C.M.negative r)ᗮ :=
    C.M.L.circular_orth C.M.W (by simp : ¬ (r=r ∧ true=false)) (C.M.plus_mem r _)
  have hd := h.drop _ ha hb hu hv (hn x) (hn y) (hn f) (hn g)
    (C.Q i r x) (C.Q i r y) (C.Q i r f) (C.Q i r g)
  have hd' := h.conjugate.drop _ (C.M.bar_pos _ ha) (C.M.bar_pos _ hb)
    (C.M.bar_pos _ hu) (C.M.bar_pos _ hv) (hp x) (hp y) (hp f) (hp g)
    (C.N i r x) (C.N i r y) (C.N i r f) (C.N i r g)
  rw [add_comm (C.N _ _ x),add_comm (C.N _ _ y),add_comm (C.N _ _ f),add_comm (C.N _ _ g)] at hd
  rw [hd,h.formula] at h₁
  rw [hd',h.conjugate.formula] at h₂
  let e := C.diffEntry i r x y f g a u + C.diffEntry i r x y f g b v
  have he := congrArg₂ (fun z w : ℂ => z - conj w) h₁ h₂
  have hm := scalar_corner (le_of_eq (congrArg norm he.symm))
  have hz : (C.entry i r x y f g a u + C.entry i r x y f g b v) -
      conj (C.entry i r x y f g (bar a) (bar u) + C.entry i r x y f g (bar b) (bar v)) = e := by
    unfold e diffEntry; rw [map_add]; ring
  have hu' := ho.dual_estimate (C.stochastic i r x) (C.stochastic i r y)
    (C.stochastic i r f) (C.stochastic i r g)
  have hv' := dual_contract (C.centeredMap i r) (C.centeredMap i r)
    (C.M.u (i,r) x) (C.M.u (i,r) y) (C.M.u (i,r) f) (C.M.u (i,r) g)
  exact hm.trans (add_le_add (add_le_add (le_dual _ _ _ _ _) (hu'.trans hv')) (congrArg norm hz).le)

end Construction
end OperatorPhaseRetrieval.Three

end

/-! The two-column trace estimate for both comparisons of earlier and later windows. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

namespace Construction
variable (C : Construction) (i : Fin 3) (r : Bool)
def dirA (x : C2) := unitVec (C.Q i r x)
def dirB (x y : C2) := unitVec (secondVec (C.Q i r x) (C.Q i r y))
def competitor (x y f g : C2) :=
  dual (C.N i r x) (C.N i r y) (C.N i r f) (C.N i r g) +
    dual (C.M.u (i,r) x) (C.M.u (i,r) y) (C.M.u (i,r) f) (C.M.u (i,r) g)

theorem dirs_positive (x y : C2) :
    C.dirA i r x ∈ C.M.positive r ∧ C.dirB i r x y ∈ C.M.positive r :=
  pair_in (C.M.plus_mem _ _) (C.M.plus_mem _ _)

theorem trace_bound (x y f g : C2) :
    ∃ P : Contraction C2 C2,
      dual (C.Q i r x) (C.Q i r y) (C.Q i r f) (C.Q i r g) ≤ C.competitor i r x y f g +
        2*‖C.diffEntry i r x y f g (C.dirA i r x) (C.M.projectOut r P (C.dirA i r x)) +
          C.diffEntry i r x y f g (C.dirB i r x y) (C.M.projectOut r P (C.dirB i r x y))‖ := by
  refine half_excess _ _ _ _ _ (fun P => ‖C.diffEntry i r x y f g (C.dirA i r x)
    (C.M.projectOut r P (C.dirA i r x)) + C.diffEntry i r x y f g (C.dirB i r x y)
      (C.M.projectOut r P (C.dirB i r x y))‖) (fun _ => norm_nonneg _) ?_
  intro P
  have hp (z) : C.Q i r z ∈ C.M.positive r := C.M.plus_mem _ _
  obtain ⟨ha,hb⟩ := C.dirs_positive i r x y
  rw [← C.M.compress_test r P (hp x) (hp y) (hp f) (hp g)]
  exact C.sign_test i r x y f g (C.M.compress_rank r P (hp x) (hp y))
    (C.M.compress_opposite _ _ _ _) ha hb (C.M.projectOut_mem _ _ _) (C.M.projectOut_mem _ _ _)

end Construction

variable {C : Construction} {B D : Batch C} {x y : Stage → C2}

theorem Batch.Comparison.trace (H : Batch.Comparison B D x y) (hx : Local B x) (hy : Local B y)
    (i : Fin 3) (r : Bool) :
    ∃ e : PairStage → ℝ, Tendsto e both (𝓝 0) ∧ ∀ z,
      dual (C.Q i r (x z.2)) (C.Q i r (y z.2)) (C.Q i r (D.x (earlyIndex z)))
        (C.Q i r (D.y (earlyIndex z))) ≤
        C.competitor i r (x z.2) (y z.2) (D.x (earlyIndex z)) (D.y (earlyIndex z)) + e z := by
  choose P hp using fun z : PairStage => C.trace_bound i r (x z.2) (y z.2)
    (D.x (earlyIndex z)) (D.y (earlyIndex z))
  let a := fun z => C.dirA i r (x z)
  let b := fun z => C.dirB i r (x z) (y z)
  let F (u : Stage → C2) (z : PairStage) :=
    C.diffEntry i r (x z.2) (y z.2) (D.x (earlyIndex z)) (D.y (earlyIndex z))
      (u z.2) (C.M.projectOut r (P z) (u z.2))
  have he (u : Stage → C2) (hu : ∀ z, u z ∈ C.M.positive r) (hn : UnitBound u) :
      Tendsto (F u) both (𝓝 0) :=
    entry_limit H hx hy i r u (fun z => C.M.projectOut r (P z) (u z.2)) hu
      (fun z => C.M.projectOut_mem _ _ _) hn
      (fun z => (C.M.projectOut_le _ _ _).trans (hn z.2))
  have ha := he a (fun z => (C.dirs_positive i r (x z) (y z)).1) (fun _ => unitVec_le _)
  have hb := he b (fun z => (C.dirs_positive i r (x z) (y z)).2) (fun _ => unitVec_le _)
  refine ⟨fun z => 2 * ‖F a z + F b z‖,?_,hp⟩
  simpa only [add_zero,norm_zero,mul_zero] using (ha.add hb).norm.const_mul 2

end OperatorPhaseRetrieval.Three

end

/-! Common linearity and centering facts for the two rank cases. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction}

theorem Window.piece_centered (D : Window C) (n : ℕ) (x : C2) : D.piece n x ∈ meanZero := by
  apply meanZero.smul_mem
  change ⟪vacuum,C.M.W.pastPart (clockCuts.cut (D.hi n)) x -
    C.M.W.pastPart (clockCuts.cut (D.lo n)) x⟫_ℂ = 0
  rw [inner_sub_right,C.M.W.prefix_inner _ _ _ ((C.M.W.mem_past _ _).mp (C.M.W.vacuum_past _)),
    C.M.W.prefix_inner _ _ _ ((C.M.W.mem_past _ _).mp (C.M.W.vacuum_past _)),sub_self]

theorem Batch.x_centered (B : Batch C) (z : Stage) : B.x z ∈ meanZero :=
  (B.D z.2).piece_centered z.1 _
theorem Batch.y_centered (B : Batch C) (z : Stage) : B.y z ∈ meanZero :=
  (B.D z.2).piece_centered z.1 _

namespace Construction
variable (C : Construction) (i : Fin 3) (r : Bool)
def QL : C2 →L[ℂ] C2 := (C.M.positive r).starProjection.comp
  (C.U i).toContinuousLinearEquiv.toContinuousLinearMap
def NL : C2 →L[ℂ] C2 := (C.M.negative r).starProjection.comp
  (C.U i).toContinuousLinearEquiv.toContinuousLinearMap

theorem Q_add (x y : C2) : C.Q i r (x+y) = C.Q i r x + C.Q i r y :=
  map_add (C.QL i r) _ _
theorem Q_smul (c : ℂ) (x : C2) : C.Q i r (c • x) = c • C.Q i r x :=
  map_smul (C.QL i r) _ _
theorem N_add (x y : C2) : C.N i r (x+y) = C.N i r x + C.N i r y :=
  map_add (C.NL i r) _ _
theorem N_smul (c : ℂ) (x : C2) : C.N i r (c • x) = c • C.N i r x :=
  map_smul (C.NL i r) _ _
@[simp] theorem Q_zero : C.Q i r 0 = 0 := map_zero (C.QL i r)
@[simp] theorem N_zero : C.N i r 0 = 0 := map_zero (C.NL i r)
theorem Q_norm (x : C2) : ‖C.Q i r x‖ ≤ ‖x‖ :=
  ((C.M.positive r).norm_starProjection_apply_le _).trans_eq ((C.U i).norm_map _)
theorem N_norm (x : C2) : ‖C.N i r x‖ ≤ ‖x‖ :=
  ((C.M.negative r).norm_starProjection_apply_le _).trans_eq ((C.U i).norm_map _)
theorem probe_add_signal (h : Signal) (x y : C2) :
    C.probe i h (x+y) = C.probe i h x + C.probe i h y :=
  map_add ((contract (C.M.W.letter h)).comp (C.M.I.coeffL.comp
    (C.U i).toContinuousLinearEquiv.toContinuousLinearMap)) _ _
@[simp] theorem probe_zero (h : Signal) : C.probe i h 0 = 0 :=
  map_zero ((contract (C.M.W.letter h)).comp (C.M.I.coeffL.comp
    (C.U i).toContinuousLinearEquiv.toContinuousLinearMap))

end Construction
end OperatorPhaseRetrieval.Three

end
