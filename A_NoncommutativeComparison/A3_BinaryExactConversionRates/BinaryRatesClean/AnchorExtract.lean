import MeshExact

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Filter Real
open scoped MatrixOrder ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem exact_estimate (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    {d : ℝ} (g : FcAt Z Y {1} d) :
    ∃ Φ : CPTPMap I G, Φ.apply (Z 1) = Y 1 ∧ Φ.apply (Z 0) ≤ exp d • Y 0 := by
  obtain ⟨_,Φ,h⟩ := g
  refine ⟨Φ,binFlag_equal (Φ.apply_isQuantumState (hz 1)) (hy 1) ?_,?_⟩
  · simpa [fcMass] using h 1
  · have u : exp (-d) • Φ.apply (Z 0) ≤ Y 0 := by
      simpa only [fcMass, Finset.mem_singleton, ite_eq_right zero_ne_one, Complex.coe_smul]
        using (loewnerLE_iff_le _ _).mp (h 0)
    have a := smul_le_smul_of_nonneg_left u (exp_pos d).le
    rwa [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul] at a

theorem anchor_above (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (t : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    {c : ℝ} (lt : fcLimit Z Y {1} < c) :
    ∃ n : ℕ, 0 < n ∧ FcAt (fcBlock Z n) (fcBlock Y n) {1} (c*n) := by
  have f := fcAt_one_of_range hz hy t
  have p := (fcLimit_spec hz hy f).2.1.trans lt.le
  obtain ⟨n,hn,a⟩ := ((eventually_gt_atTop 0).and (fcLimit_above hz hy f lt)).exists
  refine ⟨n,hn,?_⟩
  rw [mul_comm c]
  exact (fcRows_power_iff hz (fcBlock_state hy n) p n).mp a

end AnchorLift
#print axioms AnchorLift.exact_estimate
#print axioms AnchorLift.anchor_above
