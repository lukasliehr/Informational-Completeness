import OperatorPhaseRetrieval.Three.FourthMoments
import OperatorPhaseRetrieval.Three.Rotations
import OperatorPhaseRetrieval.Three.Tensors

/-! Continuity of the scalar histories, first on words and then by uniform approximation. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem continuous_family_total {ι : Type*} (p : ℝ → E →L[ℂ] E)
    (hp : ∀ t x, ‖p t x‖ ≤ ‖x‖) (u : ι → E) (hu : Total ℂ u)
    (hc : ∀ i, ContinuousOn (fun t => p t (u i)) (Set.Icc 0 1)) (z : E) :
    ContinuousOn (fun t => p t z) (Set.Icc 0 1) := by
  let S := Submodule.span ℂ (Set.range u)
  have he (x : E) (hx : x ∈ S) : ContinuousOn (fun t => p t x) (Set.Icc 0 1) := by
    refine Submodule.span_induction (p := fun y _ =>
      ContinuousOn (fun t => p t y) (Set.Icc 0 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩
      exact hc i
    · simp only [map_zero]
      exact continuousOn_const
    · intro a b _ _ ha hb
      simp only [map_add]
      exact ha.add hb
    · intro c a _ ha
      simp only [map_smul]
      exact continuousOn_const.smul ha
  have hz : z ∈ closure (S : Set E) := by
    change z ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from hu]
    trivial
  have hd (t : ℝ) (x y : E) : dist (p t x) (p t y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hp _ _
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨x,hx,hxz⟩ := Metric.mem_closure_iff.mp hz (ε/3) (by positivity)
  obtain ⟨δ,hδ,he'⟩ := Metric.continuousWithinAt_iff.mp (he x hx t ht) (ε/3) (by positivity)
  refine ⟨δ,hδ,fun {y} hy hy' => ?_⟩
  have h₁ := hd y z x
  have h₂ := hd t x z
  rw [dist_comm x z] at h₂
  linarith [he' hy hy',dist_triangle (p y z) (p y x) (p t z),
    dist_triangle (p y x) (p t x) (p t z)]

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem past_energy {s t : ℝ} (h : s ≤ t) (z : C2) :
    ‖W.pastPart (A.cut t) z - W.pastPart (A.cut s) z‖^2 =
      ‖W.pastPart (A.cut t) z‖^2 - ‖W.pastPart (A.cut s) z‖^2 := by
  have ho := (W.past (A.cut s)).inner_right_of_mem_orthogonal
    ((W.mem_past _ _).mpr (W.prefix_based _ z)) (W.prefix_diff (A.mono h) z)
  have hh := norm_add_sq (𝕜 := ℂ) (W.pastPart (A.cut s) z)
    (W.pastPart (A.cut t) z - W.pastPart (A.cut s) z)
  rw [ho,map_zero,add_sub_cancel] at hh
  linarith

theorem past_continuous_of_energy (z : C2)
    (h : ContinuousOn (fun t => ‖W.pastPart (A.cut t) z‖^2) (Set.Icc 0 1)) :
    ContinuousOn (fun t => W.pastPart (A.cut t) z) (Set.Icc 0 1) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (h t ht) (ε^2) (by positivity)
  refine ⟨δ,hδ,fun {y} hy hy' => ?_⟩
  have hdist := he hy hy'
  rw [Real.dist_eq,abs_lt] at hdist
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [dist_eq_norm]
  rcases le_total t y with hl|hl
  · rw [past_energy hl]
    exact hdist.2
  · rw [norm_sub_rev,past_energy hl]
    linarith

theorem continuous_word (w : W.LastWord A) :
    ContinuousOn (fun t => W.pastPart (A.cut t) (W.value A w)) (Set.Icc 0 1) := by
  apply past_continuous_of_energy
  have hc : ContinuousOn (fun t => ‖A.part w.last t‖^2 * ‖w.past‖^2) (Set.Icc 0 1) :=
    (A.cont _).mul continuousOn_const
  apply hc.congr
  intro t _
  dsimp only
  rw [w.pastPart_value,value,norm_product,W.norm_letter,mul_pow]
  rfl

theorem continuous_past (h : Total ℂ (W.allWords A)) (z : C2) :
    ContinuousOn (fun t => W.pastPart (A.cut t) z) (Set.Icc 0 1) := by
  refine continuous_family_total (fun t => (W.past (A.cut t)).starProjection)
    (fun t => W.past_norm _) (W.allWords A) h ?_ z
  rintro (_|w)
  · simp only [allWords,Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _)]
    exact continuousOn_const
  · exact continuous_word w

namespace Realization
variable (I : W.Realization A)

include I in
theorem past_one (z : C2) : W.pastPart (A.cut 1) z = z := by
  apply I.ext_words (W.past (A.cut 1)).starProjection (ContinuousLinearMap.id ℂ C2) _ _ z
  · exact Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _)
  · intro w
    change W.pastPart (A.cut 1) (W.value A w) = W.value A w
    rw [w.pastPart_value]
    have he : w.stop 1 = w := by simp [LastWord.stop,A.part_one]
    rw [he]

include I in
theorem past_zero (z : C2) : W.pastPart (A.cut 0) z = ⟪vacuum,z⟫_ℂ • vacuum := by
  let L : C2 →L[ℂ] C2 := (innerSL ℂ vacuum).smulRight vacuum
  apply I.ext_words (W.past (A.cut 0)).starProjection L _ _ z
  · change _ = ⟪vacuum,vacuum⟫_ℂ • vacuum
    rw [vacuum_inner,one_smul,Submodule.starProjection_eq_self_iff.mpr (W.vacuum_past _)]
  · intro w
    change W.pastPart (A.cut 0) (W.value A w) = ⟪vacuum,W.value A w⟫_ℂ • vacuum
    rw [W.word_centered,zero_smul,w.pastPart_value]
    apply norm_eq_zero.mp
    rw [value,norm_product,W.norm_letter]
    simp [LastWord.stop,A.part_zero]

end Realization
end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! Geometric energy cuts, including the scalar coordinate at time zero. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

theorem norm_vacuum : ‖vacuum‖ = 1 := by
  have he := vacuum_inner
  have hh := congrArg Complex.re he
  change RCLike.re (⟪vacuum,vacuum⟫_ℂ) = (1:ℝ) at hh
  rw [inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg vacuum]

def pairEnergy (W : WhiteNoise T) (A : CutFamily T) (f g : C2) (t : ℝ) :=
  ‖W.pastPart (A.cut t) f‖^2 + ‖W.pastPart (A.cut t) g‖^2

theorem energy_diff (f g : C2) {s t : ℝ} (h : s ≤ t) :
    W.pairEnergy A f g t - W.pairEnergy A f g s =
      ‖W.increment A s t f‖^2 + ‖W.increment A s t g‖^2 := by
  rw [pairEnergy,pairEnergy,increment,increment,past_energy h,past_energy h]
  ring

theorem energy_mono (W : WhiteNoise T) (A : CutFamily T) (f g : C2) :
    Monotone (W.pairEnergy A f g) := by
  intro s t h
  rw [← sub_nonneg,energy_diff f g h]
  positivity

theorem energy_cont (f g : C2) (h : Total ℂ (W.allWords A)) :
    ContinuousOn (W.pairEnergy A f g) (Set.Icc 0 1) :=
  ((continuous_past h f).norm.pow 2).add ((continuous_past h g).norm.pow 2)

theorem initial_bound (I : W.Realization A) {f g : C2}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    W.pairEnergy A f g 0 ≤ 1 + ‖⟪f,g⟫_ℂ‖ := by
  rw [pairEnergy,I.past_zero,I.past_zero,norm_smul,norm_smul,norm_vacuum,mul_one,mul_one,
    ← inner_conj_symm vacuum f, ← inner_conj_symm vacuum g,RCLike.norm_conj,RCLike.norm_conj]
  exact pair_bessel hf hg norm_vacuum

theorem geometric_cuts (h : Total ℂ (W.allWords A)) (f g : C2) {β : ℝ}
    (hp : 0 < β) (hβ : β ≤ W.pairEnergy A f g 1 - W.pairEnergy A f g 0) :
    ∃ a : ℕ → ℝ, StrictMono a ∧ (∀ n, a n ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ n : ℕ, W.pairEnergy A f g 1 - W.pairEnergy A f g (a n) = β * (1/2:ℝ)^n) ∧
      ∀ n : ℕ, ‖W.increment A (a n) (a (n+1)) f‖^2 +
        ‖W.increment A (a n) (a (n+1)) g‖^2 = β * (1/2:ℝ)^(n+1) := by
  let F := W.pairEnergy A f g
  have hu (n : ℕ) : F 1 - β * (1/2:ℝ)^n ∈ Set.Icc (F 0) (F 1) := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)) hp.le
    exact ⟨by unfold F; linarith,sub_le_self _ (by positivity)⟩
  have ex (n : ℕ) := intermediate_value_Icc zero_le_one (energy_cont f g h) (hu n)
  choose a ha he using ex
  have hs : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_contra! hle
    have hh := W.energy_mono A f g hle
    rw [he,he,pow_succ] at hh
    unfold F at hh
    linarith [show 0 < β * (1/2:ℝ)^n by positivity]
  refine ⟨a,hs,ha,fun n => ?_,fun n => ?_⟩
  · rw [he]; unfold F; ring
  · rw [← energy_diff f g (hs (Nat.lt_succ_self _)).le,he,he,pow_succ]
    ring

end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! The projection onto the active first order respects every history cut. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory
open scoped InnerProductSpace

theorem projection_commutes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : Submodule ℂ E) [M.HasOrthogonalProjection] (L : E →L[ℂ] E)
    (hs : ∀ x y, ⟪x,L y⟫_ℂ = ⟪L x,y⟫_ℂ) (h : ∀ x ∈ M, L x ∈ M) (z : E) :
    M.starProjection (L z) = L (M.starProjection z) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact h _ (M.orthogonalProjectionOnto z).property
  · rw [← map_sub]
    intro x hx
    rw [hs]
    exact M.inner_right_of_mem_orthogonal (h x hx) (Submodule.sub_starProjection_mem_orthogonal _)

namespace WhiteNoise
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable (W : WhiteNoise T) (A : CutFamily T) (B : Submodule ℝ T)
local notation "C2" => Lp ℂ 2 normalProduct

def bare (x : T) : W.LastWord A where
  time := 0
  last := x
  past := vacuum
  before := (W.mem_past _ _).mp (W.vacuum_past _)
  future := by rw [A.zero,Submodule.bot_orthogonal_eq_top]; trivial

theorem bare_value (w : W.LastWord A) (h : w.past = vacuum) :
    W.value A w = W.letter w.last := by
  apply Lp.ext
  filter_upwards [value_ae w,vacuum_ae] with ω he hv
  rw [he,h,hv,mul_one]

theorem cut_letter (x : T) (t : ℝ) :
    W.pastPart (A.cut t) (W.letter x) = W.letter (A.part x t) := by
  have he : W.value A (W.bare A x) = W.letter x := W.bare_value A _ rfl
  rw [← he,LastWord.pastPart_value]
  exact W.bare_value A _ rfl

abbrev activeSpace := generated (fun x : B => W.letter x.val)

theorem active_le : W.activeSpace B ≤ W.linearSpace := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (generator W.letter x.val).property
  · exact isClosed_closure

theorem active_cut (h : ∀ t x, x ∈ B → A.part x t ∈ B) (t : ℝ) (z : C2) :
    (W.activeSpace B).starProjection (W.pastPart (A.cut t) z) =
      W.pastPart (A.cut t) ((W.activeSpace B).starProjection z) := by
  refine projection_commutes _ (W.past (A.cut t)).starProjection
    (fun x y => ((W.past (A.cut t)).inner_starProjection_left_eq_right _ _).symm) ?_ z
  change W.activeSpace B ≤ (W.activeSpace B).comap
    (W.past (A.cut t)).starProjection.toLinearMap
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change W.pastPart (A.cut t) (W.letter x.val) ∈ W.activeSpace B
    rw [W.cut_letter]
    exact (generator (fun y : B => W.letter y.val) ⟨_,h t x.val x.property⟩).property
  · exact (show IsClosed (W.activeSpace B : Set C2) from isClosed_closure).preimage
      (W.past (A.cut t)).starProjection.continuous

theorem active_prefix (h : ∀ t x, x ∈ B → A.part x t ∈ B) {t : ℝ} {z : C2}
    (hz : z ∈ W.past (A.cut t)) :
    (W.activeSpace B).starProjection z ∈ W.past (A.cut t) := by
  apply Submodule.starProjection_eq_self_iff.mp
  exact (W.active_cut A B h t z).symm.trans
    (congrArg (W.activeSpace B).starProjection (Submodule.starProjection_eq_self_iff.mpr hz))

theorem active_prefix_orth {t : ℝ} {y z : C2}
    (hy : y ∈ W.activeSpace B) (ht : y ∈ W.past (A.cut t))
    (h : ∀ x ∈ B, ⟪W.letter (A.part x t),z⟫_ℂ = 0) : ⟪y,z⟫_ℂ = 0 := by
  let L := (innerSL ℂ z).comp (W.past (A.cut t)).starProjection
  have hh : W.activeSpace B ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change ⟪z,W.pastPart (A.cut t) (W.letter x.val)⟫_ℂ = 0
    rw [W.cut_letter,inner_eq_zero_symm]
    exact h _ x.property
  have he : ⟪z,(W.past (A.cut t)).starProjection y⟫_ℂ = 0 := hh hy
  rwa [Submodule.starProjection_eq_self_iff.mpr ht,inner_eq_zero_symm] at he

theorem passive_active (I : W.Realization A) (h : ∀ t x, x ∈ B → A.part x t ∈ B)
    (w : W.LastWord A) (hx : w.last ∈ Bᗮ) (hy : w.past ∈ W.activeSpace B) :
    W.value A w ∈ W.rectangles B := by
  rw [← (W.rectangles B).orthogonal_orthogonal]
  intro z hz
  rw [inner_eq_zero_symm,I.pair_past]
  apply W.active_prefix_orth A B hy ((W.mem_past _ _).mpr w.before)
  intro x hB
  let u := A.part x w.time
  let v : W.LastWord A := ⟨w.time,w.last,W.letter u,w.future,W.letter_based (A.mem_part _ _)⟩
  have he : W.value A v ∈ W.rectangles B :=
    (generator (fun p : Bᗮ × B => W.rect p.1 p.2)
      (⟨w.last,hx⟩,⟨u,h _ _ hB⟩)).property
  have hh := (W.rectangles B).inner_right_of_mem_orthogonal he hz
  rw [I.pair_past] at hh
  exact hh

end WhiteNoise
end OperatorPhaseRetrieval.Three

end

/-! Testing a whole passive block, including infinite superpositions of ordered words. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three.WhiteNoise
open MeasureTheory
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {W : WhiteNoise T} {A : CutFamily T}
local notation "C2" => Lp ℂ 2 normalProduct

def wordTensor (w : W.LastWord A) := tens (W.letter w.last) w.past

abbrev block (W : WhiteNoise T) (A : CutFamily T) (D : Submodule ℝ T) :=
  generated (fun z : {w : W.LastWord A // w.last ∈ D} => wordTensor z.val)

namespace Realization
variable (I : W.Realization A)

theorem adjoint_word (w : W.LastWord A) :
    ContinuousLinearMap.adjoint I.coeffL (wordTensor w) = W.value A w := by
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left,I.pair_past,contract_inner]
  rfl

theorem block_estimate (D : Submodule ℝ T) (M N : Submodule ℂ C2)
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    (hp : ∀ t y, y ∈ W.past (A.cut t) → M.starProjection y ∈ W.past (A.cut t))
    (hv : ∀ w : W.LastWord A, w.last ∈ D → w.past ∈ M → W.value A w ∈ N)
    (f : C2) (z : HT C2 C2) (hz : z ∈ W.block A D) (ho : I.coeff f-z ∈ (W.block A D)ᗮ) :
    ‖(tensorPart C2 M).starProjection z‖ ≤ ‖N.starProjection f‖ := by
  let L := (tensorPart C2 M).starProjection
  let J := ContinuousLinearMap.adjoint I.coeffL
  let P := W.block A D
  have he : P ≤ (P.comap L.toLinearMap) ⊓ (N.comap (J.comp L).toLinearMap) := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨w,hw⟩,rfl⟩
      let v : W.LastWord A :=
        ⟨w.time,w.last,M.starProjection w.past,w.future,(W.mem_past _ _).mp
          (hp _ _ ((W.mem_past _ _).mpr w.before))⟩
      have hh : L (wordTensor w) = wordTensor v := tensorPart_tens _ _ _
      change L (wordTensor w) ∈ P ∧ J (L (wordTensor w)) ∈ N
      rw [hh]
      refine ⟨(generator (fun z : {w : W.LastWord A // w.last ∈ D} =>
        wordTensor z.val) ⟨v,hw⟩).property,?_⟩
      unfold J
      rw [I.adjoint_word]
      exact hv v hw (M.orthogonalProjectionOnto w.past).property
    · have hP : IsClosed (P : Set (HT C2 C2)) := isClosed_closure
      have hN : IsClosed (N : Set C2) := by
        rw [← N.orthogonal_orthogonal]
        exact Submodule.isClosed_orthogonal _
      exact (hP.preimage L.continuous).inter (hN.preimage (J.comp L).continuous)
  exact test_projection I.coeffL I.norm_coeff _ _ z f
    (P.inner_right_of_mem_orthogonal (he hz).1 ho) (he hz).2

theorem passive_test (B D : Submodule ℝ T)
    (h : ∀ t x, x ∈ B → A.part x t ∈ B) (hd : D ≤ Bᗮ)
    (f : C2) (z : HT C2 C2) (hz : z ∈ W.block A D) (ho : I.coeff f-z ∈ (W.block A D)ᗮ) :
    ‖(tensorPart C2 (W.activeSpace B)).starProjection z‖ ≤
      ‖(W.rectangles B).starProjection f‖ :=
  I.block_estimate D _ _ (fun _ _ => W.active_prefix A B h)
    (fun w hw => W.passive_active A B I h w (hd hw)) f z hz ho

theorem passive_constant_test (D : Submodule ℝ T)
    (f : C2) (z : HT C2 C2) (hz : z ∈ W.block A D) (ho : I.coeff f-z ∈ (W.block A D)ᗮ) :
    ‖(tensorPart C2 (W.past (A.cut 0))).starProjection z‖ ≤
      ‖W.linearSpace.starProjection f‖ := by
  apply I.block_estimate D _ _ _ _ f z hz ho
  · intro t y _
    change W.pastPart (A.cut 0) y ∈ _
    rw [I.past_zero]
    exact (W.past _).smul_mem _ (W.vacuum_past _)
  · intro w _ hw
    have hh : w.past = ⟪vacuum,w.past⟫_ℂ • vacuum :=
      (Submodule.starProjection_eq_self_iff.mpr hw).symm.trans (I.past_zero _)
    have he : W.value A w = ⟪vacuum,w.past⟫_ℂ • W.letter w.last := by
      apply Lp.ext
      let c := ⟪vacuum,w.past⟫_ℂ
      have hp : (w.past : Paths → ℂ) =ᵐ[normalProduct] fun _ => c := by
        have h₀ : w.past = c • vacuum := hh
        rw [h₀]
        filter_upwards [Lp.coeFn_smul c vacuum,vacuum_ae] with ω hs hv
        rw [hs,Pi.smul_apply,hv,smul_eq_mul,mul_one]
      filter_upwards [value_ae w,hp,Lp.coeFn_smul c (W.letter w.last)] with ω h₁ h₂ h₃
      change _ = (c • W.letter w.last) ω
      rw [h₁,h₂,h₃,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he]
    exact (W.linearSpace).smul_mem _ (generator W.letter w.last).property

end Realization
end OperatorPhaseRetrieval.Three.WhiteNoise

end

/-! The two passive observations of a shared earlier array cannot both concentrate. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
local notation "C2" => Lp ℂ 2 normalProduct

structure PassiveView (T E F : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  W : WhiteNoise T
  A : CutFamily T
  I : W.Realization A
  B : Submodule ℝ T
  D : Submodule ℝ T
  orth : D ≤ Bᗮ
  cuts : ∀ t x, x ∈ B → A.part x t ∈ B
  P : E →ₗᵢ[ℂ] C2
  U : F →L[ℂ] C2

namespace PassiveView
variable (V : PassiveView T E F)
abbrev M := V.W.past (V.A.cut 0)
abbrev N := V.W.activeSpace V.B
def earlier (x : F) := V.M.starProjection (V.U x) + V.N.starProjection (V.U x)
def low (z : HT C2 C2) :=
  (tensorPart C2 V.M).starProjection z + (tensorPart C2 V.N).starProjection z

theorem low_bound (f : C2) (z : HT C2 C2)
    (hz : z ∈ V.W.block V.A V.D) (ho : V.I.coeff f-z ∈ (V.W.block V.A V.D)ᗮ) :
    ‖V.low z‖ ≤ ‖V.W.linearSpace.starProjection f‖ +
      ‖(V.W.rectangles V.B).starProjection f‖ :=
  (norm_add_le _ _).trans (add_le_add (V.I.passive_constant_test _ f z hz ho)
    (V.I.passive_test _ _ V.cuts V.orth f z hz ho))

theorem low_approx (x z : HT C2 C2) :
    ‖V.low x‖ ≤ ‖V.low z‖ + 2 * ‖x-z‖ := by
  have he : V.low x - V.low z = V.low (x-z) := by
    unfold low
    rw [map_sub,map_sub]
    abel
  have h := (norm_sub_norm_le (V.low x) (V.low z))
  rw [he] at h
  have hb : ‖V.low (x-z)‖ ≤ ‖x-z‖ + ‖x-z‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((tensorPart C2 V.M).norm_starProjection_apply_le _)
      ((tensorPart C2 V.N).norm_starProjection_apply_le _))
  linarith

def Observed (l : Filter ι) (w : ι → HT E F) : Prop :=
  ∃ (f : ι → C2) (z : ι → HT C2 C2) (K : ℝ), 0 ≤ K ∧ (∀ i, ‖f i‖ ≤ K) ∧
    Tendsto (fun i => massOne (f i)) l (𝓝 0) ∧
    (∀ i, z i ∈ V.W.block V.A V.D) ∧
    (∀ i, V.I.coeff (f i) - z i ∈ (V.W.block V.A V.D)ᗮ) ∧
    Tendsto (fun i => ‖pack V.P V.U (w i) - z i‖) l (𝓝 0)

variable [CompleteSpace T] {l : Filter ι} {w : ι → HT E F}

theorem low_decay (h : V.Observed l w) :
    Tendsto (fun i => ‖V.low (pack V.P V.U (w i))‖) l (𝓝 0) := by
  obtain ⟨f,z,K,hK,hf,h₁,hz,ho,he⟩ := h
  obtain ⟨_,h₂,h₃⟩ := V.W.vanishing_projections V.B hK hf h₁
  refine squeeze_zero (fun i => norm_nonneg _) (fun i =>
    (V.low_approx _ _).trans (add_le_add (V.low_bound (f i) (z i) (hz i) (ho i)) le_rfl)) ?_
  simpa only [mul_zero,add_zero] using (h₂.add h₃).add (he.const_mul 2)

theorem recovery (V' : PassiveView T E F) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c*‖x‖^2 ≤ ‖V.earlier x‖^2 + ‖V'.earlier x‖^2)
    (h₁ : V.Observed l w) (h₂ : V'.Observed l w) :
    Tendsto (fun i => ‖w i‖) l (𝓝 0) := by
  have hh (i : ι) : c * ‖w i‖^2 ≤ ‖V.low (pack V.P V.U (w i))‖^2 +
      ‖V'.low (pack V'.P V'.U (w i))‖^2 :=
    packed_lower V.P V'.P V.U V'.U V.M V.N V'.M V'.N h (w i)
  have ht := (((V.low_decay h₁).pow 2).add ((V'.low_decay h₂).pow 2)).div_const c
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,zero_div] at ht
  have hs := squeeze_zero (fun i => sq_nonneg ‖w i‖)
    (fun i => (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hh i)) ht
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

end PassiveView
end OperatorPhaseRetrieval.Three

end

/-! Vanishing of both columns in one double summand from the two passive observations. -/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
variable {l : Filter ι}

theorem PassiveView.Observed.replace {V : PassiveView T E F} {u w : ι → HT E F}
    (h : V.Observed l u) (he : Tendsto (fun n => w n-u n) l (𝓝 0)) :
    V.Observed l w := by
  obtain ⟨f,z,K,hK,hf,h₁,hz,ho,herr⟩ := h
  refine ⟨f,z,K,hK,hf,h₁,hz,ho,?_⟩
  have hh := ((pack V.P V.U).continuous.tendsto 0).comp he
  rw [map_zero] at hh
  have hu := tendsto_zero_iff_norm_tendsto_zero.mpr herr
  have hd := hh.add hu
  simp only [Function.comp_def,map_sub,sub_add_sub_cancel,zero_add] at hd
  exact tendsto_zero_iff_norm_tendsto_zero.mp hd

theorem inverse_decay {a b : ℂ} (h : star a * a + star b * b = 1)
    {x y : ι → E} (ht : Tendsto (fun n => pairedRow a b (x n) (y n)) l (𝓝 0))
    (hs : Tendsto (fun n => pairedMate a b (x n) (y n)) l (𝓝 0)) :
    Tendsto x l (𝓝 0) ∧ Tendsto y l (𝓝 0) := by
  constructor
  · have hh := (ht.const_smul (star a)).sub (hs.const_smul b)
    simpa only [smul_zero,sub_zero,(row_inverse a b h _ _).1] using hh
  · have hh := (ht.const_smul (star b)).add (hs.const_smul a)
    simpa only [smul_zero,add_zero,(row_inverse a b h _ _).2] using hh

theorem rows_close {a b : ℂ} (h : star a * a + star b * b = 1)
    (h' : star (star a) * star a + star (-b) * (-b) = 1) (hb : b ≠ 0)
    {u v x y : ι → E} (hv : Tendsto (fun n => v n + y n) l (𝓝 0))
    (hu : Tendsto (fun n => pairedMate a b (u n) (v n)) l (𝓝 0))
    (hx : Tendsto (fun n => pairedMate (star a) (-b) (x n) (y n)) l (𝓝 0)) :
    Tendsto (fun n => pairedRow a b (u n) (v n) - pairedRow (star a) (-b) (x n) (y n))
      l (𝓝 0) := by
  have hh := (hv.sub ((hu.const_smul a).add (hx.const_smul (star a)))).const_smul (star b)⁻¹
  simp only [smul_zero,add_zero,sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have he := (row_inverse a b h (u n) (v n)).2
  have hf := (row_inverse _ _ h' (x n) (y n)).2
  rw [star_neg,neg_smul] at hf
  have hn : star b ≠ 0 := by simpa using hb
  dsimp only
  rw [← inv_smul_smul₀ hn (pairedRow a b (u n) (v n) - _)]
  congr 1
  conv_rhs => rw [smul_sub,sub_eq_add_neg,eq_sub_of_add_eq he,eq_sub_of_add_eq hf]
  abel

theorem double_recovery [CompleteSpace T] (V V' : PassiveView T E F)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c*‖x‖^2 ≤ ‖V.earlier x‖^2 + ‖V'.earlier x‖^2)
    (r : Bool) {u v x y : ι → HT E F}
    (hv : Tendsto (fun n => v n + y n) l (𝓝 0))
    (hu : Tendsto (fun n => pairedMate (alpha r) beta (u n) (v n)) l (𝓝 0))
    (hx : Tendsto (fun n => pairedMate (star (alpha r)) (-beta) (x n) (y n)) l (𝓝 0))
    (h₁ : V.Observed l (fun n => pairedRow (alpha r) beta (u n) (v n)))
    (h₂ : V'.Observed l (fun n => pairedRow (star (alpha r)) (-beta) (x n) (y n))) :
    (Tendsto u l (𝓝 0) ∧ Tendsto v l (𝓝 0)) ∧
    (Tendsto x l (𝓝 0) ∧ Tendsto y l (𝓝 0)) := by
  have hb : beta ≠ 0 := by unfold beta; exact div_ne_zero (by simp) (by norm_num)
  have he := rows_close (alpha_beta r) (alpha_beta_other r) hb hv hu hx
  have ht := tendsto_zero_iff_norm_tendsto_zero.mpr (V.recovery V' hc h h₁ (h₂.replace he))
  have hs := ht.sub he
  simp only [sub_sub_cancel,sub_zero] at hs
  exact ⟨inverse_decay (alpha_beta r) ht hu, inverse_decay (alpha_beta_other r) hs hx⟩

end OperatorPhaseRetrieval.Three

end
