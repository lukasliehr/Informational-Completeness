import OperatorPhaseRetrieval.Three.Concentration
import OperatorPhaseRetrieval.Three.Directions

/-! Three unitary settings suffice for stable phase retrieval.

The common shell limit turns the trace comparison into an area comparison.
The strict area estimate forces a real direction at every setting. The two
rank cases, followed by concentration and passive recovery, exclude failure.
-/
noncomputable section
namespace OperatorPhaseRetrieval.Three
open MeasureTheory WhiteNoise Filter Topology TopologicalSpace
open scoped InnerProductSpace
variable {C : Construction} {B : Batch C}

theorem area_vanishes (h : B.Failing) (i : Fin 3) :
    Tendsto (fun z => volumePair (C.Q i false (B.x z)) (C.Q i false (B.y z))) high (𝓝 0) := by
  choose e he hb using B.area_difference h
  have hn : Tendsto (fun z => 5 * ∑ j, e j z) both (𝓝 0) := by
    simpa only [Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ (fun j _ => he j)).const_mul 5
  apply from_late
  refine squeeze_zero (fun _ => volume_pos _ _) ?_ hn
  intro z
  have hu : C.areaQ (B.x z.2) (B.y z.2) ≤ C.areaN (B.x z.2) (B.y z.2) +
      C.areaU (B.x z.2) (B.y z.2) + ∑ j, e j z := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j z)
    rwa [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  have hs : volumePair (C.Q i false (B.x z.2)) (C.Q i false (B.y z.2)) ≤
      C.areaQ (B.x z.2) (B.y z.2) :=
    Finset.single_le_sum (f := fun j => volumePair (C.Q j false (B.x z.2))
      (C.Q j false (B.y z.2))) (fun _ _ => volume_pos _ _) (Finset.mem_univ _)
  exact hs.trans ((C.absorption (B.x_centered z.2) (B.y_centered z.2)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hu]) (by norm_num)))

theorem Construction.no_failure (C : Construction) : ¬ Failure C.U := by
  intro h
  obtain ⟨B,hB,hf,hg,ho⟩ := batch_of_failure h
  obtain ⟨q,hq,hd,hv⟩ := directions_of_vanishing hB hf hg ho (area_vanishes hB)
  have hp := private_of_directions (B := B) q hd hv
  have hs := fun j => (hp j).2.2
  have hu := side_nonzero (B := B) q hq hd hs (fun j => (hp j).1) (fun j => (hp j).2.1)
    (rank_nonzero hB hf hg ho)
  apply C.no_spike
  apply spike_of_high (C := C) (B := B) hf hg ho q hd
  intro i
  exact concentration_of_rows hB i (q i) (hq i)
    (positive_copy_of_row (B := B) i (q i) (hq i) (hp i).1 (hp i).2.1 (hs i) (hu i))
    (phase_from_rows (B := B) q hq hd hs i)
    (squeeze_zero (fun _ => norm_nonneg _) (fun z => C.N_le i true (B.x z)) (hp i).1)
    (squeeze_zero (fun _ => norm_nonneg _) (fun z => C.N_le i true (B.y z)) (hp i).2.1)

theorem stability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeparableSpace (L2 μ)] (hμ : AtomlessMeasure μ) : Goal μ := by
  obtain ⟨C⟩ := construction_exists
  exact goal_of_no_failure C.no_failure μ hμ

end OperatorPhaseRetrieval.Three

end
