import JointTransfer
import FcbMReindex

namespace FixedCatalystBridge
open Matrix BlockDiagMemory CriticalBlockStructure
open QuantumCommon hiding copies
open LieMemory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {h d f b p q e n m k l : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {Z : Fin h → Space k} {T : Fin h → Space l} {A : Fin h → Space b} {a : Fin h}

def BridgeConstruction (X : Fin h → Space d) (Y : Fin h → Space f)
    (k l p q : ℕ) : Prop :=
  ∃ (b : ℕ) (A : Fin h → Space b), (∀ i, IsFaithfulState (A i)) ∧
    b = ∑ j : Fin q, k^j.val * l^(((q-1)*p)/q-(j.val*p)/q) ∧
    Exact (copies X (2*q-1)) A ∧
    (∀ n m, q*m ≤ p*n → fixedBlocks X Y A n m) ∧
    (∀ n m, p*n ≤ q*m → fixedBlocks Y X A m n)

theorem transfer_register (xz : Exact X Z) (ty : Exact T Y)
    (w : fixedBlocks Z T A n m) : fixedBlocks X Y A n m :=
  exact_trans (exact_kron (copies_transfer xz n) (exact_id A))
    (exact_trans w (exact_kron (copies_transfer ty m) (exact_id A)))

theorem transfer_construction (xz : Exact X Z) (zx : Exact Z X) (ty : Exact T Y)
    (yt : Exact Y T) (W : BridgeConstruction Z T k l p q) :
    BridgeConstruction X Y k l p q := by
  obtain ⟨b,A,ha,hb,hc,H,K⟩ := W
  exact ⟨b,A,ha,hb,exact_trans (copies_transfer xz _) hc,
    fun _ _ h => transfer_register xz ty (H _ _ h),
    fun _ _ h => transfer_register yt zx (K _ _ h)⟩

theorem reshape_construction {G : Type} [Fintype G] [DecidableEq G]
    (L : Fin h → QCert.Sq G) (hl : ∀ i, IsFaithfulState (L i))
    (hc : Exact (copies X (2*q-1)) L)
    (H : ∀ n m, q*m ≤ p*n → fixedBlocks X Y L n m)
    (K : ∀ n m, p*n ≤ q*m → fixedBlocks Y X L m n)
    (hd : Fintype.card G =
      ∑ j : Fin q, Fintype.card (Fin d)^j.val * Fintype.card (Fin f)^(((q-1)*p)/q-(j.val*p)/q)) :
    BridgeConstruction X Y d f p q := by
  obtain ⟨A,ha,al,la⟩ := reindex_register hl
  exact ⟨_,A,ha,by simpa only [Fintype.card_fin] using hd,exact_trans hc la,
    fun _ _ h => change_register al la (H _ _ h),
    fun _ _ h => change_register al la (K _ _ h)⟩

end FixedCatalystBridge
