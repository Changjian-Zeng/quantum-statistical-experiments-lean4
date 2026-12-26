import LimitNonnegative

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

omit [DecidableEq I] in
theorem flag_strict (hz : ∀ i, IsQuantumState (Z i))
    (h : LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    {s : ℝ} (hs : 0 < s) :
    LinearMap.range (fcRows Z (fcMass {1} s) 1).mulVecLin <
      LinearMap.range (fcRows Z (fcMass {1} s) 0).mulVecLin := by
  have ne : Z 1 ≠ 0 := by
    intro e
    have a := (hz 1).2
    rw [e, Matrix.trace_zero] at a
    exact zero_ne_one a
  have p : fcMass {1} s 0 < 1 := by
    simpa only [fcMass, Finset.mem_singleton, zero_ne_one, ite_false] using
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  apply lt_of_le_not_ge
  · exact (fcRows_range_iff (show (1 : Fin 2) ≠ 0 by decide) ne).mpr
      ⟨by simp [fcMass], (fcMass_pos {1} s 0).ne', h⟩
  · exact fun q => p.ne (fcRows_range_forces (show (0 : Fin 2) ≠ 1 by decide) q)

theorem flag_rate (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (t : LinearMap.range (B 1).mulVecLin ≤ LinearMap.range (B 0).mulVecLin)
    {s : ℝ} (hs : 0 < s) :
    FcAtLeastOne (fcRows Z (fcMass {1} s)) B ↔ fcLimit Z B {1} ≤ s := by
  have z := fcRows_state hz (fun i => (fcMass_pos {1} s i).le) (fcMass_le {1} hs.le)
  rw [fcRate_single z hy (flag_strict hz h hs), and_iff_right t,
    fcFlag_limit hz hy (fcAt_one_of_range hz hy t) hs.le, max_eq_left_iff, sub_nonpos]

end ArcOrder
#print axioms ArcOrder.flag_strict
#print axioms ArcOrder.flag_rate
