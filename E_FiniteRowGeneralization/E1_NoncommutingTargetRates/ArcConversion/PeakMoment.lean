import OrderFamily
import PhaseCorrect
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open CircleRead TargetForms PeakForms CircleLimits
variable {L : Type} [Fintype L] {c : L → ℝ} {b : L} {X Y : Packet L}

theorem power_sum_bound {I : Type} [Fintype I] {x : I → ℝ} {p : ℝ}
    (hx : ∀ i, 0 < x i) (hp : 1 ≤ p) : (∑ i, x i ^ p) ≤ (∑ i, x i) ^ p := by
  let A := ∑ i, x i
  have ha : 0 ≤ A := Finset.sum_nonneg (fun i _ => (hx i).le)
  have identity {a : ℝ} (h : 0 ≤ a) : a ^ p = a * a ^ (p-1) := by
    simpa only [Real.rpow_one,add_sub_cancel] using
      Real.rpow_add_of_nonneg h (show (0:ℝ) ≤ 1 from zero_le_one) (sub_nonneg.mpr hp)
  rw [identity ha, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [identity (hx i).le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i).le
    (Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ i))
    (sub_nonneg.mpr hp)) (hx i).le

theorem moment_bound {I J : Type} [Fintype I] [Fintype J] {x : I → ℝ} {y : J → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) {p q : ℝ} (hp : 1 ≤ p)
    (e : (∑ j, y j ^ (q*p)) ≤ ∑ i, x i ^ (q*p)) :
    (∑ j, y j ^ q) ≤ (Fintype.card J : ℝ) * (∑ i, x i ^ q) := by
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg (hy j).le _)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _) (one_pos.trans_le hp)).mp ?_
  rw [← Real.rpow_mul (hy j).le]
  refine (Finset.single_le_sum (fun l _ => Real.rpow_nonneg (hy l).le _)
    (Finset.mem_univ j)).trans (e.trans ?_)
  refine le_trans (b := ∑ i, (x i ^ q) ^ p) ?_
    (power_sum_bound (fun i => Real.rpow_pos_of_pos (hx i) q) hp)
  exact Finset.sum_le_sum (fun i _ => (Real.rpow_mul (hx i).le q p).le)

def coupled (k : PhaseLabel (Pairs L)) := TargetForms.overlap (readOp k) (partner k)

theorem coupled_bound (k : PhaseLabel (Pairs L)) {p q : ℝ} (hp : 1 ≤ p)
    (e : traceValue (coupled k) (q*p) Y ≤ traceValue (coupled k) (q*p) X) :
    traceValue (coupled k) q Y ≤ (Fintype.card Y.D : ℝ) * traceValue (coupled k) q X := by
  have a : ∀ W, (coupled k W).PosDef :=
    overlap_pos (compatible_read k) (compatible_read (reflect k))
  rw [trace_eigen Y (a Y),trace_eigen X (a X)] at e ⊢
  exact moment_bound (a X).eigenvalues_pos (a Y).eigenvalues_pos hp e

end OrderFamily
