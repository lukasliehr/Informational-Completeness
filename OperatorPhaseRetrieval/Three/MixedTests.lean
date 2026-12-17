import OperatorPhaseRetrieval.Three.Shells

/-! Localizing arbitrary real test fields to their signal intervals. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise UniformSpace
open scoped InnerProductSpace TensorProduct
local notation "C2" => Lp ℂ 2 normalProduct

theorem contract_scale_left (c : ℝ) (x : C2) (z : HT C2 C2) :
    contract (c • x) z = (c:ℂ) • contract x z := by
  have he : c • x = (c:ℂ) • x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c x,Lp.coeFn_smul (c:ℂ) x] with ω hr hc
    rw [hr,hc,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  apply ext_inner_left ℂ
  intro u
  rw [he,contract_inner,inner_smul_right,contract_inner,tens,
    ← TensorProduct.smul_tmul',Completion.coe_smul,inner_smul_left,Complex.conj_ofReal]
  rfl

variable {C : Construction}
namespace Construction
variable (C : Construction)

theorem probe_add (i : Fin 3) (h k : Signal) (x : C2) :
    C.probe i (h+k) x = C.probe i h x + C.probe i k x := by
  unfold probe
  rw [C.M.W.letter_add]
  apply ext_inner_left ℂ
  intro u
  rw [inner_add_right,contract_inner,contract_inner,contract_inner]
  simp only [tens,TensorProduct.add_tmul,Completion.coe_add,inner_add_left]

theorem probe_sub (i : Fin 3) (h k : Signal) (x : C2) :
    C.probe i (h-k) x = C.probe i h x - C.probe i k x :=
  eq_sub_of_add_eq ((C.probe_add i (h-k) k x).symm.trans (by rw [sub_add_cancel]))

theorem probe_scale (i : Fin 3) (c : ℝ) (h : Signal) (x : C2) :
    C.probe i (c • h) x = (c:ℂ) • C.probe i h x := by
  unfold probe
  rw [C.M.W.letter_smul,contract_scale_left]

theorem probe_cut (i : Fin 3) (t : ℝ) (h : Signal) (x : C2) :
    C.probe i h (C.M.part t x) = C.probe i (clockCuts.part h t) x := by
  rw [probe,lateArray,C.time]
  exact C.M.I.contract_cut t _ _

def localField (a b : ℝ) (h : Signal) := clockCuts.part h b - clockCuts.part h a

theorem probe_local (i : Fin 3) (h : Signal) {x : C2} {a b : ℝ}
    (hx : C.gap a b x = x) : C.probe i h x = C.probe i (localField a b h) x := by
  rw [localField,C.probe_sub,← C.probe_cut,← C.probe_cut]
  conv_lhs => rw [← hx]
  let V := (contract (C.M.W.letter h)).comp
    (C.M.I.coeffL.comp (C.U i).toContinuousLinearEquiv.toContinuousLinearMap)
  exact map_sub V _ _

theorem active_local (d : Direction) (h : Signal) (a b : ℝ) :
    localField a b (C.M.L.active d h) = C.M.L.active d (localField a b h) := by
  simp only [localField,LabelSystem.active,C.M.L.C.commute,map_sub]

end Construction

namespace Window
variable (D : Window C)

theorem localized (n : ℕ) (x : C2) :
    C.gap (D.lo n) (D.hi n) (D.piece n x) = D.piece n x := by
  let L := (C.M.W.past (clockCuts.cut (D.hi n))).starProjection -
    (C.M.W.past (clockCuts.cut (D.lo n))).starProjection
  have he : L (C.gap (D.lo n) (D.hi n) x) = C.gap (D.lo n) (D.hi n) x := by
    have hh := D.ordered n
    have hp : C.gap (D.lo n) (D.hi n) x ∈ C.M.W.past (clockCuts.cut (D.hi n)) :=
      increment_past hh _
    have ho : C.gap (D.lo n) (D.hi n) x ∈ (C.M.W.past (clockCuts.cut (D.lo n)))ᗮ :=
      C.M.W.prefix_diff (clockCuts.mono hh) x
    unfold L
    rw [sub_apply,Submodule.starProjection_eq_self_iff.mpr hp,
      (C.M.W.past (clockCuts.cut (D.lo n))).starProjection_apply_eq_zero_iff.mpr ho,sub_zero]
  change L (D.piece n x) = _
  rw [piece,map_smul,he]

theorem direction (n : ℕ) (h : Signal) :
    ∃ (w : UnitField (D.lo n) (D.hi n)) (c : ℝ), 0 ≤ c ∧ c ≤ ‖h‖ ∧
      Construction.localField (D.lo n) (D.hi n) h = c • w.x := by
  let z := Construction.localField (D.lo n) (D.hi n) h
  by_cases hz : z = 0
  · exact ⟨D.fields n,0,le_rfl,norm_nonneg _,by rw [zero_smul]; exact hz⟩
  have hh := D.ordered n
  have hl : z ∈ (clockCuts.cut (D.lo n))ᗮ := clockCuts.diff_mem h hh
  have hu : z ∈ clockCuts.cut (D.hi n) := (clockCuts.cut _).sub_mem
    (clockCuts.mem_part h _) (clockCuts.mono hh (clockCuts.mem_part h _))
  have hn : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  refine ⟨⟨‖z‖⁻¹ • z,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hn],
    (clockCuts.cut _)ᗮ.smul_mem _ hl,(clockCuts.cut _).smul_mem _ hu⟩,‖z‖,norm_nonneg _,?_,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z).symm⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (clockCuts.diff_energy h hh).trans_le ((sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((clockCuts.cut (D.hi n)).norm_starProjection_apply_le h) 2))

end Window
end OperatorPhaseRetrieval.Three

end

/-! The active and passive error hypotheses at an actual prefix time. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.Window
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} (D : Window C)

theorem measured_gap (i : Fin 3) (n : ℕ) (x : C2) :
    C.gap (D.lo n) (D.hi n) (C.U i x) = C.U i (C.gap (D.lo n) (D.hi n) x) :=
  C.increment _ _ _ _

theorem same_energy (i : Fin 3) (n : ℕ) :
    C.energy (C.U i D.f) (C.U i D.g) 1 -
      C.energy (C.U i D.f) (C.U i D.g) (D.hi n) = (D.size n)^2 := by
  rw [C.measure_energy,C.measure_energy,D.remain,scale_sq D.pos]

theorem test_control (i : Fin 3) (w : D.Fields) {s : Finset ℕ}
    (hs : ∀ n ∈ s, 1 ≤ n) {t : ℝ} (ht : t ≤ 1) (h : ∀ n ∈ s, D.hi n ≤ t) :
    (Weights.dyadic hs D.pos).Controlled C.M.W (D.intervals w) (C.pre i t D.f) ∧
    (Weights.dyadic hs D.pos).Controlled C.M.W (D.intervals w) (C.pre i t D.g) := by
  have he (n : ℕ) : ‖(D.intervals w).gap C.M.W (C.U i D.f) n‖^2 +
      ‖(D.intervals w).gap C.M.W (C.U i D.g) n‖^2 = (D.size n)^2 := by
    change ‖C.gap (D.lo n) (D.hi n) (C.U i D.f)‖^2 +
      ‖C.gap (D.lo n) (D.hi n) (C.U i D.g)‖^2 = _
    rw [D.measured_gap,D.measured_gap,LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map,D.gap_energy]
  constructor
  · exact intervals_control _ _ ht h (g := C.U i D.g)
      (((C.U i).norm_map _).trans_le D.first) (fun n _ => D.same_energy i n) (fun n _ => he n)
  · apply intervals_control _ _ ht h (g := C.U i D.f)
      (((C.U i).norm_map _).trans_le D.second)
    · intro n _
      have hh := D.same_energy i n
      unfold Construction.energy pairEnergy at hh
      unfold pairEnergy
      rw [add_comm,add_comm (‖C.M.W.pastPart _ (C.U i D.g)‖^2)]
      exact hh
    · intro n _
      exact (add_comm _ _).trans (he n)

theorem pre_small (i : Fin 3) {n : ℕ} {t : ℝ} (ht : t ≤ 1) (h : D.hi n ≤ t) :
    ‖C.pre i t D.f - C.pre i (D.lo n) D.f‖ ≤ 2*D.size n ∧
    ‖C.pre i t D.g - C.pre i (D.lo n) D.g‖ ≤ 2*D.size n := by
  have he (x : C2) : ‖C.pre i t x - C.pre i (D.lo n) x‖^2 ≤
      ‖C.gap (D.lo n) 1 x‖^2 := by
    have hh := increment_le (W := C.M.W) (A := clockCuts) ht ((D.ordered n).trans h) x
    rw [Construction.pre,Construction.pre,← C.time,← C.time,← map_sub,LinearIsometryEquiv.norm_map]
    exact hh
  have hh : ‖C.gap (D.lo n) 1 D.f‖^2 + ‖C.gap (D.lo n) 1 D.g‖^2 =
      2 * (D.size n)^2 := by rw [C.gap_end,C.gap_end,D.tail_energy]
  have hn := D.size_pos n
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    nlinarith only [he D.f,he D.g,hh,sq_nonneg ‖C.gap (D.lo n) 1 D.f‖,
      sq_nonneg ‖C.gap (D.lo n) 1 D.g‖,sq_nonneg (D.size n)]

def passiveTest (i : Fin 3) (j : Cell) (w : D.Fields) {t u : ℝ} (h : UnitField t u)
    {s : Finset ℕ} (hs : ∀ n ∈ s, 1 ≤ n) (ht : t ≤ 1) (ha : ∀ n ∈ s, D.hi n ≤ t)
    (x y : C2) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : (Weights.dyadic hs D.pos).Passive C2 where
  label n := C.M.W.letter (h.passive C j (w n)).x
  unit n _ := (C.M.W.norm_letter _).trans (h.passive C j (w n)).unit
  orth n _ m _ hnm := by
    rw [C.M.W.letter_inner,h.passive_gram,D.orth_fields w hnm,Complex.ofReal_zero]
  f := C.pre i t D.f
  g := C.pre i t D.g
  f₀ n := C.pre i (D.lo n) D.f
  g₀ n := C.pre i (D.lo n) D.g
  tailF n hn := (D.pre_small i ht (ha n hn)).1
  tailG n hn := (D.pre_small i ht (ha n hn)).2
  u := C.lateArray i x
  v := C.lateArray i y
  hu := (C.M.I.norm_coeff (C.U i x)).trans (((C.U i).norm_map _).trans_le hx)
  hv := (C.M.I.norm_coeff (C.U i y)).trans (((C.U i).norm_map _).trans_le hy)

end OperatorPhaseRetrieval.Three.Window

end

/-! Identification of both passive tests and of the active main term
on the same separated input tensor. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {t u : ℝ} {s : Finset ℕ}
namespace Window
variable (D : Window C) (w : D.Fields) (h : UnitField t u)

def packet (n : ℕ) (hn : D.hi n ≤ t) : PairLabel clockCuts :=
  ⟨D.lo n,t,(D.ordered n).trans hn,(w n).x,h.x,(w n).lo,
    clockCuts.mono hn (w n).hi,h.lo⟩

theorem pre_pre (i : Fin 3) (z : C2) {n : ℕ} (hn : D.hi n ≤ t) :
    C.M.part (D.lo n) (C.pre i t z) = C.pre i (D.lo n) z :=
  prefix_prefix ((D.ordered n).trans hn) _

theorem fixed_pre (n : ℕ) (x : C2) :
    C.M.part (D.lo n) (C.M.part (D.lo n) x) = C.M.part (D.lo n) x :=
  prefix_prefix le_rfl _

theorem passive_actual (i : Fin 3) (j : Cell) (hs : ∀ n ∈ s, 1 ≤ n) (ht : t ≤ 1)
    (ha : ∀ n ∈ s, D.hi n ≤ t) (x y : C2) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    (D.passiveTest i j w h hs ht ha x y hx hy).test n =
    observes C i t D.f D.g x y Test.one (h.passive C j (w n)).x := by
  rw [observes,Test.one_act,Test.one_act,moment,Construction.probe,Construction.probe,contract_inner,contract_inner]
  rfl

theorem passive_main (i : Fin 3) (j : Cell) (hi : i ≠ j.1)
    (hs : ∀ n ∈ s, 1 ≤ n) (ht : t ≤ 1) (ha : ∀ n ∈ s, D.hi n ≤ t)
    (x y : C2) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) (hn : n ∈ s) :
    let z := (j,D.packet w h n (ha n hn))
    (D.passiveTest i j w h hs ht ha x y hx hy).principal n =
      (C.principalTest i z (C.M.part (D.lo n) D.f) y -
        C.principalTest i z (C.M.part (D.lo n) D.g) x).im := by
  intro z
  have he (f g : C2) : C.principalTest i z (C.M.part (D.lo n) f) g =
      ⟪tens (C.M.W.letter (h.passive C j (w n)).x) (C.pre i (D.lo n) f),C.lateArray i g⟫_ℂ := by
    have hh := D.fixed_pre n (C.U i f)
    unfold Construction.principalTest
    dsimp only [z,Letters.prev,LabelSystem.place,packet]
    rw [if_neg (by simpa using hi : ¬decide (i = j.1) = true),if_neg hi,C.time]
    unfold Model.part at hh
    rw [hh,contract_inner]
    rfl
  rw [he,he]
  rfl

theorem active_main (j : Cell) (x y : C2) (n : ℕ) (hn : D.hi n ≤ t) :
    let z := (j,D.packet w h n hn)
    let L := fun f => C.probe j.1 (h.active C j.2).x f
    Weights.mainTerm (D.intervals w) C.M.W (C.pre j.1 t D.f) (C.pre j.1 t D.g) (L x) (L y) n =
      (C.principalTest j.1 z (C.M.part (D.lo n) D.f) y -
        C.principalTest j.1 z (C.M.part (D.lo n) D.g) x).im := by
  intro z L
  have he (f g : C2) : C.principalTest j.1 z (C.M.part (D.lo n) f) g =
      ⟪C.M.W.value clockCuts ((D.intervals w).word C.M.W (C.pre j.1 t f) n),L g⟫_ℂ := by
    let p := C.M.L.place j.1 j (D.packet w h n hn)
    have hw : p.innerWord C.M.W (C.U j.1 (C.M.part (D.lo n) f)) =
        (D.intervals w).word C.M.W (C.pre j.1 t f) n := by
      have hh := D.pre_pre j.1 f hn
      have h₀ : C.M.part (D.lo n) (C.U j.1 (C.M.part (D.lo n) f)) =
          C.M.part (D.lo n) (C.pre j.1 t f) := by
        rw [C.time,D.fixed_pre,hh]
        rfl
      unfold Letters.innerWord Intervals.word
      congr 1
    have hp : p.prev C.M.W (C.U j.1 (C.M.part (D.lo n) f)) =
        C.M.W.value clockCuts ((D.intervals w).word C.M.W (C.pre j.1 t f) n) := by
      rw [Letters.prev,if_pos (show p.active = true by simp [p,LabelSystem.place]),hw]
    have hl : p.later = (h.active C j.2).x := by simp [p,LabelSystem.place,packet,UnitField.active]
    change ⟪p.prev _ _,contract (C.M.W.letter p.later) (C.lateArray j.1 g)⟫_ℂ = _
    rw [hp,hl]
    rfl
  rw [he,he]
  rfl

end Window
end OperatorPhaseRetrieval.Three

end

/-! A finite weighted estimate in terms of actual measurements, on the
chosen three maps. The same late field is used for every earlier test. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct
variable {C : Construction} {t u : ℝ} {s : Finset ℕ}

def cellMoment (C : Construction) (i : Fin 3) (d : Direction) (h w : Signal)
    (x y f g : C2) :=
  moment (C.probe i w f) (C.probe i w g)
    (C.probe i (C.M.L.active d h) x) (C.probe i (C.M.L.active d h) y)

theorem moment_scale (a : ℝ) (x y f g : C2) :
    moment ((a:ℂ) • x) ((a:ℂ) • y) f g = a * moment x y f g := by
  rw [moment,moment,inner_smul_left,inner_smul_left,← mul_sub]
  simp

def coeffWeight (r : ℝ) (n : ℕ) := 1 / (n:ℝ) / scale r n

namespace Window
variable (D : Window C) (w : D.Fields) (h : UnitField t u)

theorem contracted_eq (i : Fin 3) (x : C2) (n : ℕ) (hn : D.hi n ≤ t) :
    Weights.contracted (D.intervals w) C.M.I (C.pre i t x) n =
      (D.size n:ℂ) • C.probe i (w n).x (D.piece n x) := by
  have he (a : ℝ) (ha : a ≤ t) :
      C.M.part a (C.pre i t x) = C.M.part a (C.U i x) := prefix_prefix ha _
  have hh : (D.intervals w).gap C.M.W (C.pre i t x) n =
      C.gap (D.lo n) (D.hi n) (C.U i x) := by
    change C.M.part (D.hi n) (C.pre i t x) - C.M.part (D.lo n) (C.pre i t x) = _
    rw [he _ hn,he _ ((D.ordered _).trans hn)]
    rfl
  rw [Weights.contracted,hh]
  exact D.probe_gap i n (w n).x x

theorem finite_test (j : Cell) (hs : ∀ n ∈ s, 1 ≤ n) (ht : t ≤ 1) (ha : ∀ n ∈ s, D.hi n ≤ t)
    (x y : C2) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h₁ : |∑ n ∈ s, coeffWeight D.r n * observes C j.1 t D.f D.g x y
      ((D.intervals w).m C.M.W n) (h.active C j.2).x| ≤ 1)
    (h₂ : ∀ i : Fin 3, i ≠ j.1 →
      |∑ n ∈ s, coeffWeight D.r n * observes C i t D.f D.g x y
        Test.one (h.passive C j (w n)).x| ≤ 1) :
    |∑ n ∈ s, 1/(n:ℝ) * cellMoment C j.1 j.2 h.x (w n).x x y (D.X n) (D.Y n)| ≤
      1 + 2*(24/Real.sqrt (D.r/2) + 20*Real.sqrt (harm s)) +
        (2*1 + 4*(2*Real.sqrt (harm s))) / weightT j.2.1 := by
  let a := Weights.dyadic hs D.pos
  let f := C.pre j.1 t D.f
  let g := C.pre j.1 t D.g
  let z := fun v => C.probe j.1 (h.active C j.2).x v
  have hz (v : C2) (hv : ‖v‖ ≤ 1) : ‖z v‖ ≤ 1 :=
    (C.probe_bound _ _ _).trans (by rw [(h.active C j.2).unit,one_mul]; exact hv)
  let p := fun i => D.passiveTest i j w h hs ht ha x y hx hy
  have hp (i : Fin 3) (hi : i ≠ j.1) :
      |∑ n ∈ s, a.b n * (p i).test n| ≤ 1 := by
    simp only [p,D.passive_actual]
    exact h₂ i hi
  obtain ⟨hf,hg⟩ := D.test_control j.1 w hs ht ha
  have he (n : ℕ) (hn : n ∈ s) :
      weightT j.2.1 * Weights.mainTerm (D.intervals w) C.M.W f g (z x) (z y) n =
        (p (j.1+1)).principal n + (p (j.1+2)).principal n := by
    unfold p z f g
    rw [D.active_main w h j x y n (ha n hn),D.passive_main _ _ _ _ (next_ne _) _ _ _ _ _ _ _ _ hn,
      D.passive_main _ _ _ _ (last_ne _) _ _ _ _ _ _ _ _ hn]
    exact C.principal_moments (j,D.packet w h n (ha n hn)) _ _ x y
      (D.fixed_pre n D.f) (D.fixed_pre n D.g)
  have hh := Weights.averaged (D.intervals w) C.M.I (p (j.1+1)) (p (j.1+2))
    (active_weight_pos j.2.1) (fun n hn => D.interval_level w (hs n hn)) hf hg (hz x hx) (hz y hy)
    h₁ (hp _ (next_ne _)) (hp _ (last_ne _)) he
  refine le_trans (le_of_eq ?_) hh
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [Weights.cross,D.contracted_eq w j.1 D.f n (ha n hn),D.contracted_eq w j.1 D.g n (ha n hn),
    moment_scale,← mul_assoc]
  have hw : (Weights.dyadic hs D.pos).b n * D.size n = 1/(n:ℝ) :=
    div_mul_cancel₀ _ (D.size_pos n).ne'
  rw [hw]
  rfl

end Window
end OperatorPhaseRetrieval.Three

end

/-! The two-window moment limit. Late fields are independent of the
earlier index. The earlier test direction may depend on all three indices. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem finite_small {p : ℕ → Stage → ℝ} (s : Finset ℕ) (b : ℕ → ℝ)
    (h : ∀ i, Tendsto (p i) high (𝓝 0)) :
    ∀ᶠ z in high, |∑ n ∈ s, b n * p n z| ≤ 1 := by
  have hh : Tendsto (fun z => ∑ n ∈ s, b n * p n z) high (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum s (fun n _ => (h n).const_mul (b n))
  exact (hh.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))).mono fun _ he => le_of_lt he

theorem harm_constant {r : ℝ} (hr : 0 < r) (d : Bool) {s : Finset ℕ} (hs : 1 ≤ harm s) :
    1 + 2*(24/Real.sqrt (r/2) + 20*Real.sqrt (harm s)) +
      (2*1 + 4*(2*Real.sqrt (harm s))) / weightT d ≤
    (41 + 48/Real.sqrt (r/2) + 10/weightT d) * Real.sqrt (harm s) := by
  have hk : 1 ≤ Real.sqrt (harm s) := Real.one_le_sqrt.mpr hs
  have hw : 0 < weightT d := active_weight_pos _
  have hh := mul_le_mul_of_nonneg_right hk (show 0 ≤ (Real.sqrt (r/2))⁻¹ by positivity)
  have he := mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hw.le)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

variable {C : Construction}
namespace Batch

/-- D supplies the earlier windows. B supplies the late time intervals.
The earlier signals are used as prefixes in the late tests. -/
structure Comparison (B D : Batch C) (x y : Stage → C2) : Prop where
  unitX : ∀ z, ‖x z‖ ≤ 1
  unitY : ∀ z, ‖y z‖ ≤ 1
  order : ∀ n, ∀ᶠ z : Stage in high, (D.D z.2).hi n ≤ B.lo z
  tests : B.Quiet D.f D.g x y

theorem compare_self (B : Batch C) (h : B.Failing) : Comparison B B B.x B.y := by
  refine ⟨fun z => (B.D z.2).norm_X _,fun z => (B.D z.2).norm_Y _,?_,B.quiet h⟩
  intro n
  filter_upwards [high_index.eventually (eventually_gt_atTop n)] with z hz
  exact (B.D z.2).inc.monotone hz

variable {B D : Batch C} {x y : Stage → C2}

theorem Comparison.limit (H : Comparison B D x y) (j : Cell)
    (h : ∀ z, UnitField (B.lo z) (B.hi z)) (w : ∀ z : Stage, (D.D z.2).Fields) :
    Tendsto (fun a : PairStage => cellMoment C j.1 j.2 (h a.2).x (w a.2 a.1).x
      (x a.2) (y a.2) (D.x (earlyIndex a)) (D.y (earlyIndex a))) both (𝓝 0) := by
  let m := fun n (z : Stage) => ((D.D z.2).intervals (w z)).m C.M.W n
  let t₁ (n : ℕ) (z : Stage) := observes C j.1 (B.lo z) (D.f z) (D.g z) (x z) (y z)
    (m n z) ((h z).active C j.2).x
  let t₂ (i : Fin 3) (n : ℕ) (z : Stage) := observes C i (B.lo z) (D.f z) (D.g z) (x z) (y z)
    Test.one ((h z).passive C j (w z n)).x
  have he (n : ℕ) : Tendsto (t₁ n) high (𝓝 0) := by
    refine H.tests j.1 (fun z => (h z).active C j.2) (m n) (4*Window.level n)
      (by unfold Window.level; positivity) (Eventually.of_forall fun _ => le_rfl) ?_
    exact (H.order n).mono fun z hz => (D.D z.2).test_based (w z) hz
  have hk (i : Fin 3) (n : ℕ) : Tendsto (t₂ i n) high (𝓝 0) := by
    exact H.tests i (fun z => (h z).passive C j (w z n)) (fun _ => Test.one) 1 zero_le_one
      (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => Test.one_based C _)
  let e (n : ℕ) (z : Stage) := cellMoment C j.1 j.2 (h z).x (w z n).x
    (x z) (y z) ((D.D z.2).X n) ((D.D z.2).Y n)
  apply weighted_limit (p := high) e (41 + 48/Real.sqrt (D.scale/2) + 10/weightT j.2.1)
  intro s hs hs'
  have hu : ∀ᶠ z : Stage in high, ∀ n ∈ s, (D.D z.2).hi n ≤ B.lo z :=
    (eventually_all_finset s).mpr (fun n _ => H.order n)
  have hv : ∀ᶠ z : Stage in high, ∀ i,
      |∑ n ∈ s, coeffWeight D.scale n * t₂ i n z| ≤ 1 :=
    eventually_all.mpr fun i => finite_small s _ (hk i)
  filter_upwards [hu,finite_small s (coeffWeight D.scale) he,hv] with z horder h₁ h₂
  rw [← D.uniform z.2] at h₁ h₂ ⊢
  exact ((D.D z.2).finite_test (w z) (h z) j hs ((B.D z.2).interval z.1).2
    horder (x z) (y z) (H.unitX z) (H.unitY z) h₁ (fun i _ => h₂ i)).trans
      (harm_constant (D.D z.2).pos _ hs')

end Batch
end OperatorPhaseRetrieval.Three

end

/-! The averaged moment implication for any bounded deterministic tests on
a specified active real coordinate. All time supports are handled internally. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology
open scoped InnerProductSpace
local notation "C2" => Lp ℂ 2 normalProduct

theorem scalar_tendsto_zero {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (K : ℝ)
    (hg : Tendsto g l (𝓝 0)) (h : ∀ i, |f i| ≤ K * |g i|) : Tendsto f l (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,sub_zero]
  exact squeeze_zero (fun i => abs_nonneg _) h (by simpa using hg.abs.const_mul K)

theorem moment_scale_right (a : ℝ) (x y f g : C2) :
    moment x y ((a:ℂ) • f) ((a:ℂ) • g) = a * moment x y f g := by
  rw [moment,moment,inner_smul_right,inner_smul_right,← mul_sub]
  simp

variable {C : Construction} {B D : Batch C} {x y : Stage → C2}

def Local (B : Batch C) (x : Stage → C2) : Prop :=
  ∀ z, C.gap (B.lo z) (B.hi z) (x z) = x z

theorem Batch.localX (B : Batch C) : Local B B.x := fun _ => Window.localized _ _ _
theorem Batch.localY (B : Batch C) : Local B B.y := fun _ => Window.localized _ _ _

theorem Batch.Comparison.test (H : Batch.Comparison B D x y) (hx : Local B x) (hy : Local B y)
    (j : Cell) (h : Stage → Signal) (w : PairStage → Signal)
    {K L : ℝ} (hb : ∀ z, ‖h z‖ ≤ K) (hw : ∀ a, ‖w a‖ ≤ L) :
    Tendsto (fun a : PairStage => cellMoment C j.1 j.2 (h a.2) (w a)
      (x a.2) (y a.2) (D.x (earlyIndex a)) (D.y (earlyIndex a))) both (𝓝 0) := by
  choose v r hr hr' he using fun z : Stage => (B.D z.2).direction z.1 (h z)
  choose u s hs hs' hf using fun (z : Stage) n => (D.D z.2).direction n (w (n,z))
  apply scalar_tendsto_zero (L*K) (H.limit j v u)
  rintro ⟨n,z⟩
  have ha (a : Stage → C2) (hh : Local B a) :
      C.probe j.1 (C.M.L.active j.2 (h z)) (a z) =
        (r z:ℂ) • C.probe j.1 (C.M.L.active j.2 (v z).x) (a z) := by
    rw [C.probe_local _ _ (hh z),C.active_local,he z]
    unfold LabelSystem.active
    rw [map_smul,C.probe_scale]
  have hc (a : Stage → C2) (hh : Local D a) :
      C.probe j.1 (w (n,z)) (a (earlyIndex (n,z))) =
        (s z n:ℂ) • C.probe j.1 (u z n).x (a (earlyIndex (n,z))) := by
    rw [C.probe_local _ _ (hh (earlyIndex (n,z)))]
    exact (congrArg (fun t => C.probe j.1 t (a (earlyIndex (n,z)))) (hf z n)).trans
      (C.probe_scale _ _ _ _)
  dsimp only [cellMoment]
  rw [ha x hx,ha y hy,hc D.x D.localX,hc D.y D.localY,moment_scale,moment_scale_right,
    abs_mul,abs_mul,abs_of_nonneg (hr z),abs_of_nonneg (hs z n),← mul_assoc]
  have hr₀ := (hr' z).trans (hb z)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((hs' z n).trans (hw _)) hr₀ (hr z) ((hs z n).trans ((hs' z n).trans (hw _))))
    (abs_nonneg _)

end OperatorPhaseRetrieval.Three

end
