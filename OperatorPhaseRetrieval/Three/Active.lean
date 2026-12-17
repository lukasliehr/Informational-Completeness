import Mathlib.Analysis.InnerProductSpace.Dual
import OperatorPhaseRetrieval.Three.MixedTests

/-! No diagonal in the ordered product. If an ordered array has vanishing
pairings against every earlier history in a channel, it has zero contraction
in that channel, even against a field crossing every time cut. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T}

theorem partition_times (A : CutFamily T) {n : ℕ} (u : ℕ → T) (t : ℕ → ℝ)
    (hu : ∀ i < n, u i ∈ (A.cut (t i))ᗮ)
    (ho : ∀ i j, i < j → j ≤ n → u i ∈ A.cut (t j))
    (hne : ∀ i < n, u i ≠ 0) : ∀ i < n, t i ≤ t (i+1) := by
  intro i hi
  by_contra! h
  have hh := A.mono h.le (ho i (i+1) (Nat.lt_succ_self _) hi)
  exact hne _ hi (inner_self_eq_zero.mp ((hu i hi) _ hh))

theorem increment_sum (W : WhiteNoise T) (A : CutFamily T) (z : C2)
    (n : ℕ) (t : ℕ → ℝ) (ht : ∀ i < n, t i ≤ t (i+1)) :
    ∑ i : Fin n, ‖W.increment A (t i.val) (t (i.val+1)) z‖^2 ≤ ‖z‖^2 := by
  let e (i : ℕ) := ‖W.pastPart (A.cut (t i)) z‖^2
  calc
    _ = ∑ i : Fin n, (e (i.val+1)-e i.val) :=
      Finset.sum_congr rfl fun i _ => past_energy (ht i.val i.isLt) _
    _ = e n - e 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => e (i+1) - e i)]
      exact Finset.sum_range_sub _ _
    _ ≤ _ := (sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (W.past_norm _ _) _)

namespace WhiteNoise.Realization
variable (I : W.Realization A) (L : T →ₗᵢ[ℝ] T)

def slice (z : C2) (x : T) := contract (W.letter (L x)) (I.coeff z)

theorem slice_add (z : C2) (x y : T) :
    I.slice L z (x+y) = I.slice L z x + I.slice L z y := by
  unfold slice
  rw [map_add,W.letter_add]
  apply ext_inner_left ℂ
  intro u
  rw [inner_add_right,contract_inner,contract_inner,contract_inner]
  simp only [tens,TensorProduct.add_tmul,UniformSpace.Completion.coe_add,inner_add_left]

theorem slice_zero (z : C2) : I.slice L z 0 = 0 := by
  have h := I.slice_add L z 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem slice_sum (z : C2) {ι : Type*} (s : Finset ι) (u : ι → T) :
    I.slice L z (∑ i ∈ s, u i) = ∑ i ∈ s, I.slice L z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [I.slice_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,I.slice_add,ih]

theorem slice_bound {a b : ℝ} (z : C2) {x : T}
    (hx : L x ∈ (A.cut a)ᗮ) (hy : L x ∈ A.cut b) :
    ‖I.slice L z x‖ ≤ ‖x‖ * ‖W.increment A a b z‖ := by
  have he : I.slice L z x = contract (W.letter (L x)) (I.coeff (W.increment A a b z)) := by
    change _ = contract _ (I.coeffL (W.pastPart (A.cut b) z - W.pastPart (A.cut a) z))
    rw [map_sub,map_sub]
    change _ = contract _ (I.coeff _) - contract _ (I.coeff _)
    rw [I.contract_cut,I.contract_cut,CutFamily.part,CutFamily.part,
      Submodule.starProjection_eq_self_iff.mpr hy,(A.cut a).starProjection_apply_eq_zero_iff.mpr hx]
    have hz : W.letter 0 = 0 := norm_eq_zero.mp (by rw [W.norm_letter,norm_zero])
    rw [hz]
    have ht : contract (0:C2) (I.coeff z) = 0 := by
      apply ext_inner_left ℂ
      intro y
      rw [contract_inner,inner_zero_right]
      simp [tens,UniformSpace.Completion.coe_zero]
    rw [ht,sub_zero]
    rfl
  rw [he]
  refine (contract_norm _ _).trans ?_
  rw [W.norm_letter,L.norm_map]
  exact mul_le_mul_of_nonneg_left (I.norm_coeff _) (norm_nonneg _)

theorem slice_past {s : ℝ} {x : T} (hx : L x ∈ A.cut s) (z : C2) :
    I.slice L z x ∈ W.past (A.cut s) := by
  have hh := I.contract_past s (L x) z
  rw [I.contract_cut,CutFamily.part,Submodule.starProjection_eq_self_iff.mpr hx] at hh
  exact hh

end WhiteNoise.Realization
end OperatorPhaseRetrieval.Three

end

/-! A time-local Hilbert-Schmidt operator on a continuous nest vanishes. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T}

theorem orthogonal_sum_complex {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [LinearOrder ι] (v : ι → E)
    (h : ∀ i j, i < j → ⟪v i,v j⟫_ℂ = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  refine sum_norm_sq _ v ?_
  intro i _ j _ hij
  change (⟪v i,v j⟫_ℂ).re = 0
  rcases lt_or_gt_of_ne hij with h'|h'
  · rw [h _ _ h',Complex.zero_re]
  · rw [inner_eq_zero_symm.mp (h _ _ h'),Complex.zero_re]

namespace WhiteNoise.Realization
variable (I : W.Realization A) (L : T →ₗᵢ[ℝ] T)

theorem no_diagonal (z : C2)
    (hp : ∀ t x, x ∈ A.cut t → L x ∈ A.cut t)
    (hf : ∀ t x, x ∈ (A.cut t)ᗮ → L x ∈ (A.cut t)ᗮ)
    (ho : ∀ t x, x ∈ (A.cut t)ᗮ → I.slice L z x ∈ (W.past (A.cut t))ᗮ)
    (x : T) : I.slice L z x = 0 := by
  by_cases hx : x = 0
  · rw [hx,I.slice_zero]
  by_contra hn
  have hh : 0 < ‖I.slice L z x‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  obtain ⟨n,hN⟩ := exists_nat_gt (‖x‖^2 * ‖z‖^2 / ‖I.slice L z x‖^2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hN
  obtain ⟨u,t,hu,ht,he,hs⟩ := A.partition x n (by exact_mod_cast hn')
  have hv (i : ℕ) (hi : i < n) : u i ≠ 0 := by
    intro hz
    have h := hs i hi
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact (by positivity : 0 < ‖x‖^2/(n:ℝ)).ne h
  have ht' := partition_times A u t hu ht hv
  have horth (i j : Fin n) (hij : i < j) : ⟪I.slice L z (u i),I.slice L z (u j)⟫_ℂ = 0 :=
    (W.past (A.cut (t j))).inner_right_of_mem_orthogonal
      (I.slice_past L (hp _ _ (ht i j hij j.isLt.le)) z) (ho _ _ (hu j j.isLt))
  have hsum : ‖I.slice L z x‖^2 ≤ ‖x‖^2/(n:ℝ) * ‖z‖^2 := by
    calc
      _ = ∑ i : Fin n, ‖I.slice L z (u i)‖^2 := by
        have hg := congrArg (I.slice L z) he
        rw [I.slice_sum] at hg
        rw [← hg]
        exact orthogonal_sum_complex (fun i : Fin n => I.slice L z (u i)) horth
      _ ≤ ‖x‖^2/(n:ℝ) * ∑ i : Fin n, ‖W.increment A (t i) (t (i.val+1)) z‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hh' := I.slice_bound L z (hf _ _ (hu i i.isLt))
          (hp _ _ (ht i (i.val+1) (Nat.lt_succ_self _) i.isLt))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hh' 2
        rwa [mul_pow,hs i i.isLt] at hsq
      _ ≤ _ := mul_le_mul_of_nonneg_left (increment_sum W A z n t ht') (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hn'] at hsum
  rw [div_lt_iff₀ hh] at hN
  linarith

end WhiteNoise.Realization
end OperatorPhaseRetrieval.Three

end

/-! The terminal complement is invisible to active tests after its
deterministic coefficients are removed. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Model
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (M : Model) (i : Fin 3) (d : Direction)

def noBranch (z : C2) : Prop :=
  ∀ p : PairLabel clockCuts, ∀ x, M.part p.start x = x →
    ⟪(M.L.place i (i,d) p).act M.W x,z⟫_ℂ = 0

private theorem same_word (v w : M.W.LastWord clockCuts)
    (ht : v.time = w.time) (hl : v.last = w.last) (hp : v.past = w.past) : v = w := by
  cases v; cases w; congr

theorem inner_cut_word (v : M.W.LastWord clockCuts) {t : ℝ} (ht : v.time ≤ t)
    {h : Signal} (hh : h ∈ (clockCuts.cut t)ᗮ) {z : C2}
    (hz : M.noBranch i d z) :
    ⟪M.W.value clockCuts (v.stop t),M.I.slice (M.L.C.map (.inl d)) z h⟫_ℂ = 0 := by
  let w := v.stop t
  let p : PairLabel clockCuts :=
    ⟨v.time,t,ht,w.last,h,w.future,clockCuts.mem_part v.last t,hh⟩
  let a := M.L.place i (i,d) p
  have he : a.prev M.W v.past = M.W.value clockCuts w := by
    have hu : a.innerWord M.W v.past = w := by
      have hb : M.part v.time v.past = v.past :=
        Submodule.starProjection_eq_self_iff.mpr ((M.W.mem_past _ _).mpr v.before)
      exact M.same_word _ _ rfl rfl hb
    rw [Letters.prev,if_pos (show a.active = true by simp [a,LabelSystem.place]),hu]
  have hl : a.later = M.L.C.map (.inl d) h := by simp [a,LabelSystem.place,p,LabelSystem.active]
  have h₀ : M.part v.time v.past = v.past :=
    Submodule.starProjection_eq_self_iff.mpr ((M.W.mem_past _ _).mpr v.before)
  have ho : ⟪M.W.value clockCuts (a.outerWord M.W v.past),z⟫_ℂ = 0 :=
    hz p v.past h₀
  rw [M.I.pair_past] at ho
  change ⟪a.prev M.W v.past,contract (M.W.letter a.later) (M.I.coeff z)⟫_ℂ = 0 at ho
  rw [he,hl] at ho
  exact ho

theorem terminal_invisible {z : C2}
    (hz : M.noBranch i d z)
    (h₀ : ∀ x, ⟪(M.L.mode M.W d).vector x,z⟫_ℂ = 0) (h : Signal) :
    M.I.slice (M.L.C.map (.inl d)) z h = 0 := by
  refine M.I.no_diagonal _ z (fun _ _ => M.L.C.past _) (fun _ _ => M.L.C.future _) ?_ h
  intro t x hx
  let L := M.I.slice (M.L.C.map (.inl d)) z x
  let P := (M.W.past (clockCuts.cut t)).starProjection
  have hp (y : C2) : ⟪L,P y⟫_ℂ = 0 := by
    apply M.I.ext_words ((innerSL ℂ L).comp P) 0 _ _ y
    · change ⟪L,P vacuum⟫_ℂ = 0
      unfold P
      rw [Submodule.starProjection_eq_self_iff.mpr (M.W.vacuum_past _),inner_eq_zero_symm]
      have he := M.I.pair_past (M.W.bare clockCuts (M.L.active d x)) z
      rw [M.W.bare_value clockCuts _ rfl] at he
      exact he.symm.trans (h₀ x)
    · intro v
      change ⟪L,P (M.W.value clockCuts v)⟫_ℂ = 0
      rcases le_total v.time t with he|he
      · rw [inner_eq_zero_symm]
        change ⟪M.part t (M.W.value clockCuts v),L⟫_ℂ = 0
        rw [show M.part t (M.W.value clockCuts v) = _ from v.pastPart_value t]
        exact M.inner_cut_word i d v he hx hz
      · unfold P
        rw [(M.W.past (clockCuts.cut t)).starProjection_apply_eq_zero_iff.mpr
          (value_future v he),inner_zero_right]
  intro y hy
  have hh := hp y
  unfold P at hh
  rw [Submodule.starProjection_eq_self_iff.mpr hy] at hh
  exact inner_eq_zero_symm.mp hh

end OperatorPhaseRetrieval.Three.Model

end

/-! The two sign projections of one active group. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem on_generators {ι : Type*} (v : ι → C2) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P Q : C2 →L[ℂ] F)
    (h : ∀ i, P (v i) = Q (v i)) (x : C2) (hx : x ∈ generated v) : P x = Q x := by
  let L := P-Q
  have he : generated v ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (h i)
  exact sub_eq_zero.mp (he hx)

theorem Realization.on_linear {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {W : WhiteNoise T} {A : CutFamily T} (I : W.Realization A) {x : C2}
    (hx : x ∈ W.linearSpace) (y : C2) :
    contract y (I.coeff x) = ⟪y,x⟫_ℂ • vacuum := by
  refine on_generators W.letter ((contract y).comp I.coeffL)
    ((innerSL ℂ y).smulRight vacuum) ?_ _ hx
  intro u
  have he : W.value A (W.bare A u) = W.letter u := W.bare_value A _ rfl
  change contract y (I.coeff (W.letter u)) = ⟪y,W.letter u⟫_ℂ • vacuum
  conv_lhs => rw [← he,I.coeff_word,contract_tens]
  rfl

namespace Model
variable (M : Model) (r : Bool)
abbrev plus (x : C2) := (M.positive r).starProjection x
abbrev minus (x : C2) := (M.negative r).starProjection x
def signs (x : C2) := M.plus r x + M.minus r x

theorem plus_mem (x : C2) : M.plus r x ∈ M.positive r :=
  ((M.positive r).orthogonalProjectionOnto _).property

theorem minus_mem (x : C2) : M.minus r x ∈ M.negative r :=
  ((M.negative r).orthogonalProjectionOnto _).property

theorem signs_linear (x : C2) : M.signs r x ∈ M.W.linearSpace :=
  M.W.active_le _ (M.visible.add_mem (M.sign_visible _ _ (M.plus_mem _ _))
    (M.sign_visible _ _ (M.minus_mem _ _)))

theorem signs_terminal (i : Fin 3) (x : C2) : M.signs r x ∈ (M.L.alphabet i).terminal M.W :=
  ((M.L.alphabet i).terminal M.W).add_mem
    (M.L.circular_terminal _ _ _ _ (M.plus_mem _ _))
    (M.L.circular_terminal _ _ _ _ (M.minus_mem _ _))

theorem sign_residual (x : C2) (k : Bool) (h : Signal) :
    ⟪(M.L.circular M.W r k).vector h,x - M.signs r x⟫_ℂ = 0 := by
  have h₁ := M.L.circular_orth M.W (r := r) (s := r) (k := false) (l := true) (by simp)
  have h₂ := orthogonal_flip h₁
  cases k
  · have hh : (M.L.circular M.W r false).vector h ∈ M.negative r :=
      (generator _ _).property
    rw [signs,add_comm,← sub_sub,inner_sub_right,
      (M.negative r).inner_right_of_mem_orthogonal hh (h₂ (M.plus_mem _ _)),sub_zero]
    exact (M.negative r).inner_right_of_mem_orthogonal hh
      (Submodule.sub_starProjection_mem_orthogonal x)
  · have hh : (M.L.circular M.W r true).vector h ∈ M.positive r :=
      (generator _ _).property
    rw [signs,← sub_sub,inner_sub_right,
      (M.positive r).inner_right_of_mem_orthogonal hh (h₁ (M.minus_mem _ _)),sub_zero]
    exact (M.positive r).inner_right_of_mem_orthogonal hh
      (Submodule.sub_starProjection_mem_orthogonal x)

theorem real_residual (x : C2) (k : Bool) (h : Signal) :
    ⟪(M.L.mode M.W (r,k)).vector h,x - M.signs r x⟫_ℂ = 0 := by
  obtain ⟨ha,hb⟩ := M.L.recover_active M.W r h
  have ht := M.sign_residual r x true h
  have hf := M.sign_residual r x false h
  have hn : Mode.half ≠ 0 := by simp [Mode.half]
  cases k
  · have he := (inner_add_left (M.L.circular M.W r true |>.vector h)
      (M.L.circular M.W r false |>.vector h) (x-M.signs r x)).trans
      ((congrArg₂ (· + ·) ht hf).trans (zero_add _))
    rw [ha,inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (by simp [hn])
  · have he := (inner_sub_left (M.L.circular M.W r true |>.vector h)
      (M.L.circular M.W r false |>.vector h) (x-M.signs r x)).trans
      ((congrArg₂ (· - ·) ht hf).trans (sub_zero _))
    rw [hb,inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (by simp [hn])

end Model
end OperatorPhaseRetrieval.Three

end

/-! The centered part of the active coefficients is the image of the
own-setting T row under a contraction. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Construction
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (C : Construction) (i : Fin 3) (r : Bool)

def own (z : C.M.data) := C.U i (C.M.insert ((i,r),false) z)

theorem own_entry (w : C.M.Entry) :
    C.own i r (C.M.basisEntry w) =
    (C.M.L.place i (i,r,w.index.1) w.index.2).act C.M.W (C.U i w.past) := by
  let s := PairIndex.symbol (i,r) w.index
  have he : InputLabels.push C.M.D C.M.W i s w.past = C.M.input ((i,r),false) w := by
    change (choice i (i,r)).first (C.M.input ((i,r),false) w) (C.M.input ((i,r),true) w) = _
    simp [choice,rowChoice,RowChoice.first]
  exact (congrArg (C.U i) ((C.M.insert_entry _ _).trans he.symm)).trans
    (C.step i s _ w.before)

theorem own_orth (z : C.M.data) (x : Signal) :
    ⟪C.M.W.letter x,C.own i r z⟫_ℂ = 0 := by
  let L := (C.U i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (C.M.insert ((i,r),false)).toContinuousLinearMap
  apply Total.eq_maps (generator_total C.M.entry) ((innerSL ℂ (C.M.W.letter x)).comp L) 0 _ z
  intro w
  change ⟪C.M.W.letter x,C.own i r (C.M.basisEntry w)⟫_ℂ = 0
  rw [C.own_entry,inner_eq_zero_symm]
  exact Letters.orth_letter _ _ _ _ (.inl (by simp [LabelSystem.place]))

def centeredMap : Contraction C.M.data (HT C2 C2) where
  map := C.M.I.coeffL.comp ((C.U i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (C.M.insert ((i,r),false)).toContinuousLinearMap)
  bound z := (C.M.I.norm_coeff (C.own i r z)).trans_eq
    (((C.U i).norm_map _).trans (C.M.insert_norm _ _))

theorem centered_mean (z : C.M.data) (x : Signal) :
    ⟪vacuum,contract (C.M.W.letter x) ((C.centeredMap i r).map z)⟫_ℂ = 0 := by
  have he := C.M.I.pair_past (C.M.W.bare clockCuts x) (C.own i r z)
  rw [C.M.W.bare_value clockCuts _ rfl] at he
  exact he.symm.trans (C.own_orth i r z x)

set_option maxHeartbeats 500000 in
theorem own_sub (z : C2) (k : Bool) :
    C.M.noBranch i (r,k) (C.U i z - C.own i r (C.M.u (i,r) z)) := by
  intro p v hv
  let x := (C.U i).symm v
  have he : C.U i x = v := (C.U i).apply_symm_apply _
  have hx : C.M.part p.start x = x :=
    (C.time_iff i _ _).mp (by rwa [he])
  let w : C.M.Entry := ⟨(k,p),x,hx⟩
  let s := PairIndex.symbol (i,r) w.index
  have h₀ : InputLabels.push C.M.D C.M.W i s x = C.M.insert ((i,r),false) (C.M.basisEntry w) := by
    rw [C.M.insert_entry]
    change (choice i (i,r)).first (C.M.input ((i,r),false) w) (C.M.input ((i,r),true) w) = _
    simp [choice,rowChoice,RowChoice.first]
  have h₁ : (C.M.L.place i (i,r,k) p).act C.M.W v =
      C.U i (C.M.insert ((i,r),false) (C.M.basisEntry w)) := by
    have hh := C.step i s x hx
    rw [h₀,he] at hh
    exact hh.symm
  rw [h₁,own,inner_sub_right,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map,LinearIsometry.inner_map_map,← C.M.take_inner]
  exact sub_self _

end OperatorPhaseRetrieval.Three.Construction

end

/-! Exact active decomposition in every real field direction. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Construction
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (C : Construction) (i : Fin 3) (r : Bool)

def Q (x : C2) := C.M.plus r (C.U i x)
def N (x : C2) := C.M.minus r (C.U i x)
def stochastic (x : C2) := (C.centeredMap i r).map (C.M.u (i,r) x)

theorem no_residual (k : Bool) (x : C2) (h : Signal) :
    C.M.I.slice (C.M.L.C.map (.inl (r,k)))
      (C.U i x - C.own i r (C.M.u (i,r) x) - C.M.signs r (C.U i x)) h = 0 := by
  apply C.M.terminal_invisible i (r,k)
  · intro p z hz
    rw [inner_sub_right,C.own_sub i r x k p z hz,zero_sub,neg_eq_zero]
    exact C.M.signs_terminal r i (C.U i x) ((i,r,k),p) z hz
  · intro y
    have hh := C.M.real_residual r (C.U i x) k y
    rw [inner_sub_right,sub_eq_zero] at hh
    rw [inner_sub_right,inner_sub_right,hh]
    have he : ⟪(C.M.L.mode C.M.W (r,k)).vector y,C.own i r (C.M.u (i,r) x)⟫_ℂ = 0 :=
      C.own_orth i r _ _
    rw [he,sub_zero,sub_self]

theorem active_formula (k : Bool) (x : C2) (h : Signal) :
    C.probe i (C.M.L.active (r,k) h) x =
      ⟪C.M.W.letter (C.M.L.active (r,k) h),C.Q i r x + C.N i r x⟫_ℂ • vacuum +
        contract (C.M.W.letter (C.M.L.active (r,k) h)) (C.stochastic i r x) := by
  let l := C.M.W.letter (C.M.L.active (r,k) h)
  let V := (contract l).comp C.M.I.coeffL
  let a := C.own i r (C.M.u (i,r) x)
  let b := C.M.signs r (C.U i x)
  have he : V (C.U i x - a - b) = 0 := C.no_residual i r k x h
  have hb : V b = ⟪l,b⟫_ℂ • vacuum :=
    Realization.on_linear C.M.I (C.M.signs_linear _ _) l
  change V (C.U i x) = ⟪l,b⟫_ℂ • vacuum + V a
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add,hb] at he
  exact he

end OperatorPhaseRetrieval.Three.Construction

end

/-! Complex conjugation in the output Hilbert space and the two circular modes. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace ComplexConjugate
local notation "C2" => Lp ℂ 2 normalProduct

def bar : C2 →L[ℝ] C2 := Complex.conjCLE.toContinuousLinearMap.compLpL 2 normalProduct

theorem bar_ae (x : C2) : ∀ᵐ ω ∂normalProduct, bar x ω = conj (x ω) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp x

theorem bar_bar (x : C2) : bar (bar x) = x := by
  apply Lp.ext
  filter_upwards [bar_ae (bar x),bar_ae x] with ω ha hb
  rw [ha,hb,starRingEnd_self_apply]

theorem bar_smul (c : ℂ) (x : C2) : bar (c • x) = conj c • bar x := by
  apply Lp.ext
  filter_upwards [bar_ae (c • x),bar_ae x,Lp.coeFn_smul c x,
    Lp.coeFn_smul (conj c) (bar x)] with ω ha hb hc hd
  rw [ha,hc,hd,Pi.smul_apply,Pi.smul_apply,hb,smul_eq_mul,smul_eq_mul,map_mul]

theorem bar_inner (x y : C2) : ⟪bar x,bar y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [bar_ae x,bar_ae y] with ω ha hb
  simp [RCLike.inner_apply,ha,hb]

theorem bar_norm (x : C2) : ‖bar x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),bar_inner,RCLike.re_to_complex,
    Complex.conj_re,norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
  rfl

theorem bar_letter {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (W : WhiteNoise T) (x : T) : bar (W.letter x) = W.letter x := by
  apply Lp.ext
  filter_upwards [bar_ae (W.letter x),W.letter_ae x] with ω ha hb
  rw [ha,hb,Complex.conj_ofReal]

theorem bar_generated {ι : Type*} {v : ι → C2} {S : Submodule ℂ C2}
    (hc : IsClosed (S : Set C2)) (h : ∀ i, bar (v i) ∈ S)
    {z : C2} (hz : z ∈ generated v) : bar z ∈ S := by
  refine closure_minimal ?_ (hc.preimage bar.continuous) hz
  intro u hu
  change bar u ∈ S
  refine Submodule.span_induction (p := fun y _ => bar y ∈ S) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,rfl⟩; exact h i
  · rw [map_zero]; exact S.zero_mem
  · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
  · intro c v _ hv; rw [bar_smul]; exact S.smul_mem _ hv

namespace Model
variable (M : Model) (r : Bool)

theorem bar_mode (d : Direction) (x : Signal) :
    bar ((M.L.mode M.W d).vector x) = (M.L.mode M.W d).vector x := bar_letter _ _

theorem bar_sign (k : Bool) (x : Signal) :
    bar ((M.L.circular M.W r k).vector x) = (M.L.circular M.W r (!k)).vector x := by
  change bar (M.L.circularVector M.W r k x) = M.L.circularVector M.W r (!k) x
  simp only [LabelSystem.circularVector,Mode.complexPair,bar_smul,map_sub,M.bar_mode,
    Complex.conj_I,Mode.half,map_inv₀,Complex.conj_ofReal]
  cases k <;> simp [LabelSystem.handed]

theorem bar_pos {z : C2} (hz : z ∈ M.positive r) : bar z ∈ M.negative r := by
  refine bar_generated isClosed_closure ?_ hz
  intro x
  rw [M.bar_sign]
  exact (generator _ x).property

theorem bar_neg {z : C2} (hz : z ∈ M.negative r) : bar z ∈ M.positive r := by
  refine bar_generated isClosed_closure ?_ hz
  intro x
  rw [M.bar_sign]
  exact (generator _ x).property

theorem pos_neg {x y : C2} (hx : x ∈ M.positive r) (hy : y ∈ M.negative r) :
    ⟪x,y⟫_ℂ = 0 := M.L.circular_orth M.W (by simp : ¬ (r=r ∧ false=true)) hy _ hx

end Model
end OperatorPhaseRetrieval.Three

end

/-! Every vector in a circular sign has two real coordinates in the same mode. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Mode
open MeasureTheory
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] {A : CutFamily T}
  {W : WhiteNoise T} (D : Mode W A)

theorem mem (x : T) : D.vector x ∈ D.space := (generator _ x).property

theorem zero_on_mode (z : C2) (hz : z ∈ D.space)
    (h : ∀ x, ⟪D.vector x,z⟫_ℂ = 0) : z = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact on_generators D.vector (innerSL ℂ z) 0 (fun x => inner_eq_zero_symm.mp (h x)) z hz

theorem vec_add (x y : T) : D.vector (x+y) = D.vector x + D.vector y := by
  apply sub_eq_zero.mp
  apply D.zero_on_mode _ (D.space.sub_mem (D.mem _) (D.space.add_mem (D.mem _) (D.mem _)))
  intro z
  rw [inner_sub_right,inner_add_right,D.gram,D.gram,D.gram,inner_add_right,Complex.ofReal_add,sub_self]

theorem vec_scale (c : ℝ) (x : T) : D.vector (c • x) = (c:ℂ) • D.vector x := by
  apply sub_eq_zero.mp
  apply D.zero_on_mode _ (D.space.sub_mem (D.mem _) (D.space.smul_mem _ (D.mem _)))
  intro z
  rw [inner_sub_right,inner_smul_right,D.gram,D.gram,real_inner_smul_right,
    Complex.ofReal_mul,sub_self]

theorem vec_norm (x : T) : ‖D.vector x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),D.gram,RCLike.re_to_complex,
    Complex.ofReal_re,real_inner_self_eq_norm_sq]

def realLinear : T →L[ℝ] C2 :=
  LinearMap.mkContinuous
    {toFun := D.vector
     map_add' := D.vec_add
     map_smul' := by
       intro c x
       rw [RingHom.id_apply,D.vec_scale]
       apply Lp.ext
       filter_upwards [Lp.coeFn_smul (c:ℂ) (D.vector x),Lp.coeFn_smul c (D.vector x)] with ω h k
       rw [h,k,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]}
    1 (fun x => (D.vec_norm x).trans_le (one_mul _).symm.le)

def expand (x y : T) := D.vector x + Complex.I • D.vector y

theorem expand_sq (x y : T) : ‖D.expand x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [expand,norm_add_sq (𝕜 := ℂ),inner_smul_right,D.gram,norm_smul,
    Complex.norm_I,D.vec_norm,D.vec_norm,RCLike.re_to_complex]
  simp

theorem expansion [CompleteSpace T] {z : C2} (hz : z ∈ D.space) :
    ∃ x y, z = D.expand x y ∧ ‖x‖ ≤ ‖z‖ ∧ ‖y‖ ≤ ‖z‖ := by
  let L : T →L[ℝ] ℂ := ((innerSL ℂ z).restrictScalars ℝ).comp D.realLinear
  let x := (InnerProductSpace.toDual ℝ T).symm (Complex.reCLM.comp L)
  let y := (InnerProductSpace.toDual ℝ T).symm (-(Complex.imCLM.comp L))
  have he : z = D.expand x y := by
    apply sub_eq_zero.mp
    apply D.zero_on_mode _ (D.space.sub_mem hz (D.space.add_mem (D.mem _) (D.space.smul_mem _ (D.mem _))))
    intro u
    have hx : ⟪x,u⟫_ℝ = (⟪z,D.vector u⟫_ℂ).re := InnerProductSpace.toDual_symm_apply
    have hy : ⟪y,u⟫_ℝ = -(⟪z,D.vector u⟫_ℂ).im := InnerProductSpace.toDual_symm_apply
    rw [inner_sub_right,inner_add_right,inner_smul_right,D.gram,D.gram,
      real_inner_comm x u,real_inner_comm y u,hx,hy,← inner_conj_symm (D.vector u) z]
    generalize ⟪z,D.vector u⟫_ℂ = a
    apply Complex.ext <;> simp
  refine ⟨x,y,he,?_⟩
  have hh : ‖z‖^2 = ‖x‖^2 + ‖y‖^2 := by rw [he,D.expand_sq]
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    linarith [sq_nonneg ‖x‖,sq_nonneg ‖y‖]

end OperatorPhaseRetrieval.Three.Mode

end

/-! A positive label has two real quadratures. Both are supported in
the same active group. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Model
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable (M : Model) (r : Bool)

def realLabel (x y : Signal) := M.L.active (r,false) x + M.L.active (r,true) y

def axis (x y : Signal) := M.W.letter (M.realLabel r x y)

theorem axis_add (x y : Signal) :
    M.axis r x y = M.W.letter (M.L.active (r,false) x) +
      M.W.letter (M.L.active (r,true) y) := M.W.letter_add _ _

theorem axis_bar (x y : Signal) : bar (M.axis r x y) = M.axis r x y :=
  bar_letter _ _

theorem axis_norm (x y : Signal) :
    ‖M.axis r x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [axis,M.W.norm_letter,realLabel,norm_add_sq_real,LabelSystem.active,LabelSystem.active,
    M.L.C.orth _ _ (by simp),LinearIsometry.norm_map,LinearIsometry.norm_map]
  ring

theorem mode_axis (x y : Signal) :
    (M.L.circular M.W r true).expand x y =
      M.axis r ((Real.sqrt 2)⁻¹ • x) ((-(Real.sqrt 2)⁻¹) • y) +
      Complex.I • M.axis r ((Real.sqrt 2)⁻¹ • y) ((Real.sqrt 2)⁻¹ • x) := by
  rw [M.axis_add,M.axis_add]
  have he (k : Bool) (a : ℝ) (u : Signal) :
      M.W.letter (M.L.active (r,k) (a • u)) =
        (a:ℂ) • (M.L.mode M.W (r,k)).vector u :=
    (M.L.mode M.W (r,k)).vec_scale _ _
  rw [he,he,he,he]
  change M.L.circularVector M.W r true x + Complex.I • M.L.circularVector M.W r true y = _
  simp only [LabelSystem.circularVector,Mode.complexPair,LabelSystem.handed,
    if_true,Mode.half,Complex.ofReal_inv,Complex.ofReal_neg,neg_one_smul,smul_neg,sub_neg_eq_add,
    smul_add,← mul_smul]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

theorem quadratures {z : C2} (hz : z ∈ M.positive r) :
    ∃ a b c d : Signal,
      z = M.axis r a b + Complex.I • M.axis r c d ∧
      ‖a‖ ≤ ‖z‖ ∧ ‖b‖ ≤ ‖z‖ ∧ ‖c‖ ≤ ‖z‖ ∧ ‖d‖ ≤ ‖z‖ := by
  obtain ⟨x,y,h,hx,hy⟩ := (M.L.circular M.W r true).expansion hz
  have hn : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hi {v : Signal} (hv : ‖v‖ ≤ ‖z‖) : ‖(Real.sqrt 2)⁻¹ • v‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans hv
  refine ⟨_,_,_,_,h.trans (M.mode_axis r x y),hi hx,?_,hi hy,hi hx⟩
  rw [neg_smul,norm_neg]
  exact hi hy

end OperatorPhaseRetrieval.Three.Model

end
