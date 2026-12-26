import PulseData

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped Matrix.Norms.L2Operator
variable {h d p : ℕ} {X : Fin h → Space d} {a : Fin h}

theorem legal_box (P : PulseData X a) (j : Fin p → Fin h) {y : Fin p → ℝ}
    (D : ∀ i, ContDiffBump (y i)) (out : ∀ i, tsupport (D i) ⊆ P.Kᶜ)
    (dj : Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))))
    {t : ℝ} (ht : t < 1) {v : Coordinates p} (hv : v ∈ amplitudeBox p t) :
    ∃ Q : PulseData X a, Q.Z = pulseLog X a P.Z j D (1,v) ∧
      Q.K = P.K ∪ ⋃ i, tsupport (D i) := by
  let Z := pulseLog X a P.Z j D (1,v)
  let L := ⋃ i, tsupport (D i)
  have hbase (u : ℝ) (hu : u ∉ L) : Z u = P.Z u := by
    unfold Z
    rw [pulseLog_apply, Finset.sum_eq_zero, add_zero, one_smul]
    intro i _
    have h : u ∉ tsupport (D i) := fun h => hu (Set.mem_iUnion.mpr ⟨i,h⟩)
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_smul]
  have hsite (i : Fin p) (u : ℝ) (hi : u ∈ tsupport (D i)) :
      Z u = (v i * D i u) • siteVector X a (j i) (fun _ => 1) u := by
    unfold Z
    rw [pulseLog_apply, P.outside u (out i hi), smul_zero, zero_add, Finset.sum_eq_single i]
    · intro k _ hk
      have h : u ∉ tsupport (D k) := Set.disjoint_left.mp (dj hk.symm) hi
      rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_smul]
    · simp
  obtain ⟨B, hB⟩ := P.bounded
  refine ⟨{
    K := P.K ∪ L
    Z := Z
    compact := P.compact.union (isCompact_iUnion fun i => (D i).hasCompactSupport)
    measurable := pulseLog_measurable X a P.Z j D P.measurable (1,v)
    bounded := pulseLog_bounded X a P.Z j D hB (1,v)
    outside := ?_
    legal := ?_
  }, rfl, rfl⟩
  · intro u hu
    rw [hbase u (fun h => hu (Or.inr h)), P.outside u (fun h => hu (Or.inl h))]
  · intro u
    by_cases hu : u ∈ L
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      refine ⟨j i, v i * D i u, ⟨mul_nonneg (hv i).1.le (D i).nonneg, ?_⟩, hsite i u hi⟩
      exact (mul_le_of_le_one_right (hv i).1.le (D i).le_one).trans ((hv i).2.trans ht).le
    · rw [hbase u hu]
      exact P.legal u

end LieMemory
