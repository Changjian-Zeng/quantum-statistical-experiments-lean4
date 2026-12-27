import QuantumCommon.MeanDualRebase
import QuantumCommon.MeanFrameRebase

/-! Exact channels in both directions preserve all block lengths and
all upper bounds. A returned auxiliary is transformed before the
protocol and restored afterwards on the same row label. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker

variable {I J H G U V τ : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {X : τ → Sq I} {Y : τ → Sq J} {A : τ → Sq H} {B : τ → Sq G}
    {K : τ → Sq U} {D : τ → Sq V}

theorem row_plain_upper (xa : Exact X A) (ax : Exact A X) (yb : Exact Y B) (by' : Exact B Y) :
    upperBounds (blockSlopes (plainBlocks X Y)) =
      upperBounds (blockSlopes (plainBlocks A B)) := by
  rw [mean_plain_rebase xa ax yb by']

theorem row_plain_threshold (xa : Exact X A) (ax : Exact A X) (yb : Exact Y B)
    (by' : Exact B Y) (t : ℝ) :
    (∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), t ≤ r) ↔
    (∀ r ∈ upperBounds (blockSlopes (plainBlocks A B)), t ≤ r) := by
  rw [row_plain_upper xa ax yb by']

theorem row_product_iff (xa : Exact X A) (ax : Exact A X) (yb : Exact Y B) (by' : Exact B Y)
    (kd : Exact K D) (dk : Exact D K) :
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) ↔
    Exact (fun i => A i ⊗ₖ D i) (fun i => B i ⊗ₖ D i) :=
  ⟨fun h => exact_trans (exact_kron ax dk) (exact_trans h (exact_kron yb kd)),
    fun h => exact_trans (exact_kron xa kd) (exact_trans h (exact_kron by' dk))⟩

theorem row_auxiliary_iff (X : τ → Sq I) (Y : τ → Sq J) (kd : Exact K D)
    (dk : Exact D K) :
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) ↔
    Exact (fun i => X i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i) :=
  row_product_iff (exact_id X) (exact_id X) (exact_id Y) (exact_id Y) kd dk

theorem row_fixed_rebase (xa : Exact X A) (ax : Exact A X) (yb : Exact Y B) (by' : Exact B Y)
    (kd : Exact K D) (dk : Exact D K) :
    fixedBlocks X Y K = fixedBlocks A B D := by
  rw [mean_fixed_rebase xa ax yb by' K]
  exact funext fun _ => funext fun _ => propext
    ⟨frame_aux_change dk kd,frame_aux_change kd dk⟩

/-- A preparation of the auxiliary from a given number of input copies
survives both changes of representation with the same number of copies. -/
theorem row_preparation_iff (xa : Exact X A) (ax : Exact A X) (kd : Exact K D)
    (dk : Exact D K) (n : ℕ) :
    Exact (fun i => tensorPowerMat (X i) n) K ↔
    Exact (fun i => tensorPowerMat (A i) n) D :=
  ⟨fun h => exact_trans (exact_power ax n) (exact_trans h kd),
    fun h => exact_trans (exact_power xa n) (exact_trans h dk)⟩

end QuantumCommon
