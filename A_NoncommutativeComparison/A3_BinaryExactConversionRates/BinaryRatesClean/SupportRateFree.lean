import SupportRate
import QuantumCommon.BinStartSupply
import QuantumCommon.SpanConst

noncomputable section
namespace ArcRates
open SlopeForms QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem orthogonal_blocks (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : Z 0 * Z 1 = 0) (n m : ℕ) (hn : 0 < n) : plainBlocks Z B n m := by
  have e : binMiss (Z 0) (Z 1) = 0 := by
    obtain ⟨R, hr⟩ := binFlagProj_factor (Z 1)
    rw [binMiss, Matrix.trace_mul_comm, hr, ← Matrix.mul_assoc, h, Matrix.zero_mul,
      Matrix.trace_zero, Complex.zero_re]
  obtain ⟨he, hz', ht, hq, hr⟩ := binMiss_data (Z := Z 1) (hz 0)
  have hi := binFlag_supply n (hz 0) (hz 1) he hz' ht hq hr
  have hin : ![Z 0, Z 1] = Z := by funext i; fin_cases i <;> rfl
  rw [hin, e, zero_pow hn.ne'] at hi
  let Y := fun i => tensorPowerMat (B i) m
  have hs (i : Fin 2) : IsQuantumState (Y i) := tensorPowerMat_isQuantumState (hy i) m
  have out := (binStart_prepare (hs 0) (hs 1) (q := 0) le_rfl zero_le_one).mpr
    (by simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using (hs 0).1)
  have hout : ![Y 0, Y 1] = Y := by funext i; fin_cases i <;> rfl
  rw [hout] at out
  exact exact_trans hi out

theorem repeated_blocks (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : B 0 = B 1) (n m : ℕ) : plainBlocks Z B n m := by
  obtain ⟨Φ, e⟩ := constant_state_channel (Fin n → I) _ (tensorPowerMat_isQuantumState (hy 0) m)
  refine ⟨Φ, fun i => ?_⟩
  have t : B i = B 0 := by fin_cases i; rfl; exact h.symm
  rw [e, tensorPowerMat_trace, (hz i).2, one_pow, one_smul]
  exact congrArg (fun A => tensorPowerMat A m) t.symm

theorem free_blocks (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : Z 0 * Z 1 = 0 ∨ B 0 = B 1) (n m : ℕ) (hn : 0 < n) : plainBlocks Z B n m :=
  h.elim (fun e => orthogonal_blocks hz hy e n m hn) (fun e => repeated_blocks hz hy e n m)

theorem free_rate (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : Z 0 * Z 1 = 0 ∨ B 0 = B 1) :
    eventualRates (plainBlocks Z B) = Set.Ici 0 ∧
      CatalystCenterPetz.asymptoticRateOf (plainBlocks Z B) = ⊤ := by
  have f : eventualRates (plainBlocks Z B) = Set.Ici 0 := by
    ext r
    exact ⟨fun e => e.1, fun e => ⟨e, 1, fun n hn => free_blocks hz hy h n _ hn⟩⟩
  have s := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  have a : BlockStable (fun _ _ => True) :=
    ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  have t : eventualRates (fun _ _ => True) = Set.Ici 0 := by
    ext r
    exact ⟨fun e => e.1, fun e => ⟨e, 0, fun _ _ => trivial⟩⟩
  refine ⟨f, ?_⟩
  rw [← unrestricted_rate_top, rate_eq_floor s, rate_eq_floor a, f, t]

end ArcRates
#print axioms ArcRates.orthogonal_blocks
#print axioms ArcRates.repeated_blocks
#print axioms ArcRates.free_blocks
#print axioms ArcRates.free_rate
