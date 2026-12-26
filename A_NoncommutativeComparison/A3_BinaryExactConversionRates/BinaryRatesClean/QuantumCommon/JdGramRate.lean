import QuantumCommon.JdGramBlock
import QuantumCommon.JdRepairAct

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

/-- A Gram completion, a separate readout and a fixed packet suffice for
all strictly smaller rates. The same ray family occurs in both premises. -/
theorem jdGram_rate {I G F : Type} [Fintype I] [DecidableEq I] [Fintype G]
    [DecidableEq G] [Fintype F] [DecidableEq F] [Nonempty F]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {z : Fin 2 → F → ℂ} {p : Fin 2 → ℝ}
    {L r : ℝ} {n j b P M : ℕ} {S : Fin 2 → Sq (Fin b → G)}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1) (hL : 0 ≤ L)
    (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • fcBlock Y b i))
    (hg : JdGramInput (fcBlock X n) S z)
    (h : Exact X (ternary (p 0) (p 1)))
    (hj : ∀ i, 0 ≤ p i ^ j ∧ p i ^ j ≤ 1 / (1+L))
    (hb : JdGoal (fcBlock X (n+j)) (fun i => vecProj (z i)) (fcBlock Y b) P M P)
    (ha : 0 < n+j) (hp : 0 < P) (hr : 0 ≤ r)
    (hc : r * ((P:ℝ)+M) * ↑(n+j) < P*(b:ℝ)) :
    EventuallyFloor (plainBlocks X Y) r :=
  jdRepair_rate (p := p) hx hy (fun i => jdGram_ray_state (hz i)) hL hS
    (jdGram_block (fcBlock_state hx n) hz hg) h hj hb ha hp hr hc

end QuantumCommon
