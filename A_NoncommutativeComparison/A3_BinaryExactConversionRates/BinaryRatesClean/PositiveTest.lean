import FixedMap
import SplitTest
import TracePower
import TraceWeight
import PositiveOrbit
import OrbitTrace
import OrbitLimit

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {s : ℝ} {X : Sq D} {Y : Sq O} {W : Sq F}
    {Φ : CPTPMap (D ⊕ F) (O ⊕ F)}

theorem statistic_limit (hs : 0 < s) (hu : s < 1) (hw : IsUnit W)
    {Z : ℕ → Sq (I × F)} (hz : ∀ n, (Z n).PosSemidef) (h0 : Z 0 = 0)
    {K : ℝ} (hk : 0 ≤ K)
    (step : ∀ n, statistic s W (Z (n+1)) ≤ K + statistic s W (Z n)) :
    Tendsto (fun n => (Z n).trace.re / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hc,e⟩ := trace_weight_le (unit_weight I hw)
  apply sublinear_power (b:=fun n => statistic s W (Z n)) hs hu
    (mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) (Fintype.card (I × F)))) hk
    (fun n => (Complex.nonneg_iff.mp (hz n).trace_nonneg).1)
    (fun n => statistic_nonneg (hz n) s W) _ _ step
  · intro n
    rw [mul_assoc]
    exact (e _ (hz n)).trans (mul_le_mul_of_nonneg_left
      (trace_power_le ((hz n).mul_mul_conjTranspose_same _) hu) hc)
  · rw [h0,statistic,Matrix.mul_zero,Matrix.zero_mul,powSum_zero _ hu]

theorem positive_test (h : Full Φ (fromBlocks X 0 0 W) (fromBlocks Y 0 0 W) s 0)
    (hs : 0 < s) (hu : s < 1) (hw : IsUnit W) :
    ∃ T : CPMap D F, Solves Φ T := by
  let R := (liftCP D (splitR Φ)).apply (twin D)
  let V := (liftCP D (splitV Φ)).toLinearMap
  let Z : ℕ → Sq (D × F) := Nat.rec 0 (fun _ z => R + V z)
  have h0 : Z 0 = 0 := rfl
  have step (n : ℕ) : Z (n+1) = R + V (Z n) := rfl
  have hr : R.PosSemidef := (liftCP D (splitR Φ)).apply_posSemidef twin_pos
  have hv (M) (hm : M.PosSemidef) : (V M).PosSemidef :=
    (liftCP D (splitV Φ)).apply_posSemidef hm
  have hz (n : ℕ) : (Z n).PosSemidef := by
    induction n with
    | zero => rw [h0]; exact Matrix.PosSemidef.zero
    | succ n ih => rw [step]; exact hr.add (hv _ ih)
  have b (n : ℕ) : statistic s W (Z (n+1)) ≤
      statistic s X (twin D) + statistic s W (Z n) := by
    have le := (pair_test h hu twin_pos (hz n)).1 hs
    exact (le_add_of_nonneg_left <| statistic_nonneg
      (((liftCP D (splitL Φ)).apply_posSemidef twin_pos).add
        ((liftCP D (splitU Φ)).apply_posSemidef (hz n))) s Y).trans le
  have lim := statistic_limit hs hu hw hz h0 (statistic_nonneg twin_pos s X) b
  obtain ⟨H,hp,eq⟩ := positive_fixed hr hv (split_contraction D Φ) h0 step lim
  exact map_of_matrix Φ hp eq

end JointLift
#print axioms JointLift.statistic_limit
#print axioms JointLift.positive_test
