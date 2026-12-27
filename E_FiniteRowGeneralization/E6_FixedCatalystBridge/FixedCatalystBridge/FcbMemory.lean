import FcbMModel
import FcbLift

namespace FixedCatalystBridge
open Matrix BlockDiagMemory CriticalBlockStructure
open QuantumCommon hiding copies
open LieMemory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {h d f p q : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {a : Fin h} {r : ℝ}

theorem faithful_construction
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hq : 0 < q) (hp : 0 < p) (F : plainBlocks X Y q p) (R : plainBlocks Y X p q) :
    BridgeConstruction X Y d f p q := by
  obtain ⟨G,_,_,L,hl,hc,H,K,hg⟩ := fixed_bridge_faithful hx hy hq hp F R
  exact reshape_construction L hl hc H K hg

theorem supported_bridge (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hh : SupportBlocks X Y a r) : MemoryBridge X Y a r :=
  memory_bridge_of_construction hx hy sx sy diff hh (fun hz ht => faithful_construction hz ht)

theorem reversible_bridge (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hr : 0 < r) (F : OrdinarySeq X Y r) (R : OrdinarySeq Y X r⁻¹) :
    MemoryBridge X Y a r :=
  supported_bridge hx hy sx sy diff ((supported_ordinary hx hy sx sy diff hr).mp ⟨F,R⟩)

theorem varying_bridge (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hr : 0 < r) (F : VaryingSeq X Y r) (R : VaryingSeq Y X r⁻¹) :
    MemoryBridge X Y a r :=
  supported_bridge hx hy sx sy diff ((supported_varying hx hy sx sy diff hr).mp ⟨F,R⟩)

theorem reversible_bridge_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hr : 0 < r) : OrdinarySeq X Y r ∧ OrdinarySeq Y X r⁻¹ ↔ MemoryBridge X Y a r :=
  ⟨fun h => reversible_bridge hx hy sx sy diff hr h.1 h.2,
    fun h => (supported_ordinary hx hy sx sy diff hr).mpr (memory_support h)⟩

end FixedCatalystBridge
