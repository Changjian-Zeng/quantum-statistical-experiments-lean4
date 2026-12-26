import TestPower
import EdgeLimit
import RemainderLog
import RemainderTrace
import LimitTransport

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

open AnchorLift Real
variable {X Y : Packet (Fin 2)} {f : Packet (Fin 2) → ℝ} {α d : ℝ}

theorem power_step (hx : ∀ i, IsQuantumState (X.val i)) (hy : ∀ i, IsQuantumState (Y.val i))
    (g : FcAt X.val Y.val {1} d) (p : PowerTest α f) :
    (log (f X) - log (f Y)) / α ≤ d := by
  obtain ⟨Φ,a,b⟩ := exact_estimate hx hy g
  apply remaining_log (p.pos X hx) (p.pos Y hy) p.lt p.ne
  intro t ht
  obtain ⟨R,_,w⟩ := two_parts (X:=X) (W:=Y) a b ht (hy 1)
  refine ⟨f R,fun ε ep el => ?_⟩
  have n := p.mono (X:=(splitScale X (exp (-t)) (1-ε) (exp_pos _) (sub_pos.mpr el)).sum
    (splitScale R 1 ε one_pos ep)) (W:=Y) (w ε ep el)
  rwa [p.add,p.scale,p.scale,one_rpow,one_mul] at n

theorem trace_step (hx : ∀ i, IsQuantumState (X.val i)) (hy : ∀ i, IsQuantumState (Y.val i))
    (g : FcAt X.val Y.val {1} d) (p : TraceTest f) : f Y - f X ≤ d := by
  obtain ⟨Φ,a,b⟩ := exact_estimate hx hy g
  apply remaining_trace
  intro t ht
  obtain ⟨R,hR,w⟩ := two_parts (X:=X) (W:=Y) a b ht (hy 1)
  refine ⟨f R,fun ε ep el => ?_⟩
  have n := p.mono (X:=(splitScale X (exp (-t)) (1-ε) (exp_pos _) (sub_pos.mpr el)).sum
    (splitScale R 1 ε one_pos ep)) (W:=Y) (w ε ep el)
  rwa [p.add,p.scale X _ _ _ _ (hx 1),p.scale R _ _ _ _ hR,div_one] at n

theorem residual_power (hx : ∀ i, IsQuantumState (X.val i)) (hy : ∀ i, IsQuantumState (Y.val i))
    (g : fcLimit X.val Y.val {1} = 0) (p : PowerTest α f) : α * f X ≤ α * f Y := by
  have z : (log (f X) - log (f Y)) / α ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε ep
    rw [zero_add]
    obtain ⟨n,hn,w⟩ := anchor_above hx hy (full_range (Y.hp 1) (Y.hp 0)).le
      (show fcLimit X.val Y.val {1} < ε by rwa [g])
    have a := power_step (X:=X.tensor n) (Y:=Y.tensor n)
      (fcBlock_state hx n) (fcBlock_state hy n) w p
    rw [power_eval p hx hn,power_eval p hy hn,log_pow,log_pow, ← mul_sub,
      mul_div_assoc,mul_comm ε] at a
    exact le_of_mul_le_mul_left a (Nat.cast_pos.mpr hn)
  rcases lt_or_gt_of_ne p.ne with e|e
  · have l := (div_le_iff_of_neg e).mp z
    rw [zero_mul,sub_nonneg] at l
    exact mul_le_mul_of_nonpos_left ((log_le_log_iff (p.pos Y hy) (p.pos X hx)).mp l) e.le
  · have l := (div_le_iff₀ e).mp z
    rw [zero_mul,sub_nonpos] at l
    exact mul_le_mul_of_nonneg_left ((log_le_log_iff (p.pos X hx) (p.pos Y hy)).mp l) e.le

theorem residual_trace (hx : ∀ i, IsQuantumState (X.val i)) (hy : ∀ i, IsQuantumState (Y.val i))
    (g : fcLimit X.val Y.val {1} = 0) (p : TraceTest f) : f Y ≤ f X := by
  apply sub_nonpos.mp
  apply le_of_forall_pos_le_add
  intro ε ep
  rw [zero_add]
  obtain ⟨n,hn,w⟩ := anchor_above hx hy (full_range (Y.hp 1) (Y.hp 0)).le
    (show fcLimit X.val Y.val {1} < ε by rwa [g])
  have a := trace_step (X:=X.tensor n) (Y:=Y.tensor n)
    (fcBlock_state hx n) (fcBlock_state hy n) w p
  rw [trace_eval p hx hn,trace_eval p hy hn, ← mul_sub,mul_comm ε] at a
  exact le_of_mul_le_mul_left a (Nat.cast_pos.mpr hn)

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.power_step
#print axioms PinnedRates.Faithful.trace_step
#print axioms PinnedRates.Faithful.residual_power
#print axioms PinnedRates.Faithful.residual_trace