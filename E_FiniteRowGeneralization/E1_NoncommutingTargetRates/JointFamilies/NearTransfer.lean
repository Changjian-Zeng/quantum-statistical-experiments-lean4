import TraceChannel
import RowTransport

/-! The perturbation is chosen on a single copy, before the block
length. The error and the distinguished row are preserved by
postprocessing with one channel shared by the entire family. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker

variable {I J H G U V τ : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- No support restriction is imposed on the perturbed states. -/
def NearTarget (Y : τ → Sq J) (hy : ∀ i, IsQuantumState (Y i)) (o : τ) (ε : ℝ)
    (P : (τ → Sq J) → Prop) : Prop :=
  ∃ (Z : τ → Sq J) (hz : ∀ i, IsQuantumState (Z i)),
    Z o = Y o ∧ (∀ i, traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 < ε) ∧ P Z

def NearPlain (X : τ → Sq I) (Y : τ → Sq J) (hy : ∀ i, IsQuantumState (Y i))
    (o : τ) (ε : ℝ) : Prop :=
  NearTarget Y hy o ε (fun Z => ∃ N : ℕ, ∀ n ≥ N, plainBlocks X Z n n)

def NearProduct (X : τ → Sq I) (Y : τ → Sq J) (K : τ → Sq U)
    (hy : ∀ i, IsQuantumState (Y i)) (o : τ) (ε : ℝ) : Prop :=
  NearTarget Y hy o ε (fun Z =>
    Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))

variable {X : τ → Sq I} {Y : τ → Sq J} {A : τ → Sq H} {B : τ → Sq G}
    {K : τ → Sq U} {D : τ → Sq V}

theorem row_near_transfer {P : (τ → Sq J) → Prop} {Q : (τ → Sq G) → Prop}
    {o : τ} {ε : ℝ} {hy : ∀ i, IsQuantumState (Y i)} {hb : ∀ i, IsQuantumState (B i)}
    (yb : Exact Y B) (push : ∀ {Z W}, Exact Z W → P Z → Q W)
    (h : NearTarget Y hy o ε P) : NearTarget B hb o ε Q := by
  obtain ⟨Z,hz,ho,hd,hp⟩ := h
  obtain ⟨T,hT⟩ := yb
  have e : B = fun i => T.apply (Y i) := funext fun i => (hT i).symm
  subst B
  refine ⟨fun i => T.apply (Z i), fun i => ⟨T.apply_posSemidef (hz i).1,
    (T.apply_trace _).trans (hz i).2⟩, congrArg T.apply ho, ?_,
    push ⟨T,fun _ => rfl⟩ hp⟩
  exact fun i => lt_of_le_of_lt (row_channel_distance T (hz i) (hy i)) (hd i)

theorem row_near_plain_iff (xa : Exact X A) (ax : Exact A X) (yb : Exact Y B)
    (by' : Exact B Y) (hy : ∀ i, IsQuantumState (Y i)) (hb : ∀ i, IsQuantumState (B i))
    (o : τ) (ε : ℝ) :
    NearPlain X Y hy o ε ↔ NearPlain A B hb o ε := by
  unfold NearPlain
  constructor
  · apply row_near_transfer yb
    rintro Z W zw ⟨N,h⟩
    exact ⟨N,fun n hn => mean_plain_transport ax (h n hn) zw⟩
  · apply row_near_transfer by'
    rintro W Z wz ⟨N,h⟩
    exact ⟨N,fun n hn => mean_plain_transport xa (h n hn) wz⟩

theorem row_near_product_iff (xa : Exact X A) (ax : Exact A X) (yb : Exact Y B)
    (by' : Exact B Y) (kd : Exact K D) (dk : Exact D K)
    (hy : ∀ i, IsQuantumState (Y i)) (hb : ∀ i, IsQuantumState (B i)) (o : τ) (ε : ℝ) :
    NearProduct X Y K hy o ε ↔ NearProduct A B D hb o ε := by
  unfold NearProduct
  constructor
  · apply row_near_transfer yb
    intro Z W zw h
    exact exact_trans (exact_kron ax dk) (exact_trans h (exact_kron zw kd))
  · apply row_near_transfer by'
    intro W Z wz h
    exact exact_trans (exact_kron xa kd) (exact_trans h (exact_kron wz dk))

end QuantumCommon
