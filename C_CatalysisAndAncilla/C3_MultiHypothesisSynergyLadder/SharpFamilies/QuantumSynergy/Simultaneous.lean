import QuantumSynergy.Scalable

namespace QuantumSynergy
open CatalystCenterPetz

variable {h d : ℕ}

def Simultaneous (K : Experiment h d) : Prop :=
  ∃ T : CPTPMap ((h+1)*d) (h*d), ∀ q : ℕ, ∀ i : Fin h,
    T.apply (matTensor (sourceAt q h i) (K i)) = matTensor (targetAt q h i) (K i)

set_option maxHeartbeats 700000 in
/-- Use the central test once. The maps on its active blocks are
independent of the numerical parameter, as is the whole channel. -/
theorem simultaneous_iff (hh : 3 ≤ h) (K : Experiment h d)
    (hk : IsPairwiseNonOrthogonal K) : Simultaneous K ↔ ¬ CommonEquality K := by
  constructor
  · rintro ⟨T,act⟩
    exact (scalable_test 0 hh K hk).1.mpr ⟨T, act 0⟩
  · intro bad
    have miss : ¬ MultiHypCatalysis.HasSpanningWord K :=
      fun w => bad ((semantic_iff (by omega) K hk).mpr w)
    obtain ⟨M⟩ := exists_minimalCatalystCentralDecomp hk.1 K
    let D := M.toCentralDecomp
    have all (j : Fin M.m) := universal_proper hh (D.activeSet j)
      (fun he => miss (full_to_walk K hk.2.1 M j he))
    choose Φ act using all
    refine ⟨centralMeasureActCPTP D Φ, fun q i => ?_⟩
    rw [centralMeasureActCPTP_apply_tensor]
    have term : ∀ j : Fin M.m,
        matTensor ((Φ j).apply (sourceAt q h i)) (D.P j * K i * D.P j) =
          matTensor (targetAt q h i) (D.P j * K i) := by
      intro j
      rw [D.proj_mul_catalyst_eq_sandwich i j]
      by_cases hi : i ∈ D.activeSet j
      · rw [act j q i hi]
      · have zero : D.P j * K i = 0 := by
          by_contra hnz
          exact hi ((D.mem_activeSet_iff hk.2.1 j i).mpr hnz)
        rw [zero]
        ext a b
        simp [matTensor_apply]
    simp_rw [term, ← matTensor_sum_right, ← Finset.sum_mul, D.P_sum, Matrix.one_mul]

end QuantumSynergy
