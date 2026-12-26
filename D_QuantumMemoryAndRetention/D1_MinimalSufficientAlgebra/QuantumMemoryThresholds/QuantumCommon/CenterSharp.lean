import QuantumCommon.CenterCoverage
import QuantumCommon.CenterChain
import QuantumCommon.CenterPath
import QuantumCommon.CenterGap

namespace QuantumCommon
open CatalystCenterPetz Matrix
variable {d k : ℕ}

theorem path_distance {K : Experiment (d+1) d}
    (ha : ∀ i j : Fin (d+1), K i * K j ≠ 0 ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (w : List (Fin (d+1))) (i j : Fin (d+1))
    (hn : K i * (w.map K).prod * K j ≠ 0) : j.val ≤ i.val + w.length + 1 := by
  induction w generalizing i with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.mul_one] at hn
    exact ((ha i j).mp hn).2
  | cons t w ih =>
    rw [List.map_cons,List.prod_cons] at hn
    have ht : K i * K t ≠ 0 := fun e => hn (by rw [← Matrix.mul_assoc,e,Matrix.zero_mul,Matrix.zero_mul])
    have hu : K t * (w.map K).prod * K j ≠ 0 := fun e => hn (by rw [Matrix.mul_assoc,e,Matrix.mul_zero])
    have h₁ := ih t hu
    have h₂ := ((ha i t).mp ht).2
    rw [List.length_cons]
    omega

/-- At every positive dimension even rank-one rows can require d−1 intermediate factors. -/
theorem path_word_sharp (hd : 0 < d) :
    ∃ K : Experiment (d+1) d, IsValidExperiment K ∧ (∀ i, (K i).rank = 1) ∧
      IsLeast {n : ℕ | ∃ w : List (Fin (d+1)), w.length = n ∧
        K 0 * (w.map K).prod * K (Fin.last d) ≠ 0} (d-1) := by
  obtain ⟨K,hk,hr,ha⟩ := path_family hd
  have aux (w : List (Fin (d+1))) (hn : K 0 * (w.map K).prod * K (Fin.last d) ≠ 0) :
      d-1 ≤ w.length := by
    have h := path_distance ha w 0 _ hn
    rw [Fin.val_last,Fin.val_zero] at h
    omega
  obtain ⟨w,hw,hn⟩ := (center_bounded_word hk _ _).mp (path_full hk hr ha)
  rw [hr] at hw
  refine ⟨K,hk,hr,⟨w,le_antisymm hw (aux w hn),hn⟩,?_⟩
  rintro _ ⟨z,rfl,hz⟩
  exact aux z hz

/-- The source and target probes use just two faithful diagonal qubit states.
The catalyst has d-dimensional pure rows. -/
theorem critical_catalyst (hd : 0 < d) :
    ∃ K : Experiment (d+1) d, IsValidExperiment K ∧ (∀ i, (K i).rank = 1) ∧
      RestrictionPass (probeSource 0 (Fin.last d)) (probeTarget 0) K d ∧
      catalyticAsymptoticRate (probeSource 0 (Fin.last d)) (probeTarget 0) K = 0 := by
  obtain ⟨K,hk,hr,ha⟩ := path_family hd
  refine ⟨K,hk,hr,probe_pass_of_missing hd hk _ _ ?_,le_antisymm (le_of_not_gt ?_) bot_le⟩
  · intro m hm f _ p q hp hq
    exact path_gap hk ha hm f hp hq
  · intro hp
    have hne : (0 : Fin (d+1)) ≠ Fin.last d := by
      intro e
      have h := congrArg Fin.val e
      rw [Fin.val_zero,Fin.val_last] at h
      omega
    exact (probe_coupled hd hk hne).mp hp (path_full hk hr ha)

theorem dimension_test_iff (hd : 0 < d) : DimensionTest d k ↔ d+1 ≤ k := by
  refine ⟨fun ht => ?_,dimension_test_upper hd⟩
  by_contra! h
  obtain ⟨K,hk,_,hr,hz⟩ := critical_catalyst hd
  have hh := ht K hk (by decide : 0 < 2) (probeSource 0 (Fin.last d)) (probeTarget 0)
    (probe_source_valid _ _) (probe_target_valid _)
    (fun _ _ => by simp only [probeSource,full_flag_top])
    (fun m hm => hr m (by omega))
  exact hh.ne' hz

theorem least_dimension_test (hd : 0 < d) :
    IsLeast {k | DimensionTest d k} (d+1) :=
  ⟨dimension_test_upper hd le_rfl,fun _ h => (dimension_test_iff hd).mp h⟩

end QuantumCommon
