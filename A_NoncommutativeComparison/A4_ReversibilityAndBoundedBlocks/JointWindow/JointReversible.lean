import JointExchange
import JointSupport
import JointIsometry
import JointTransfer

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker

variable {d f h b c : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {r : ℝ} {a : Fin h}

def SharedSupport (X : Fin h → Space d) (a : Fin h) : Prop :=
  ∀ i, LinearMap.range (X i).mulVecLin = LinearMap.range (X a).mulVecLin

/-- The numerator and denominator are bounded by the physical support ranks. -/
def SupportBlocks (X : Fin h → Space d) (Y : Fin h → Space f)
    (a : Fin h) (r : ℝ) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
    p ≤ (X a).rank - 1 ∧ q ≤ (Y a).rank - 1 ∧ r = (p:ℝ)/q ∧
    Exact (copies X q) (copies Y p) ∧ Exact (copies Y p) (copies X q)

theorem supported_rows (hx : ∀ i, IsQuantumState (X i)) (sx : SharedSupport X a) :
    ∃ k : ℕ, ∃ Z : Fin h → Space k, k = (X a).rank ∧
      (∀ i, IsFaithfulState (Z i)) ∧ Exact X Z ∧ Exact Z X := by
  obtain ⟨k,J,Z,hj,hk,hz,he⟩ := shared_frame hx a sx
  exact ⟨k,Z,hk,hz,frame_exact hj hz a he⟩

theorem support_correspondence {k l : ℕ} {Z : Fin h → Space k} {T : Fin h → Space l}
    (hk : k = (X a).rank) (hl : l = (Y a).rank)
    (xz : Exact X Z) (zx : Exact Z X) (yt : Exact Y T) (ty : Exact T Y) :
    SupportBlocks X Y a r ↔ ExchangeBlocks Z T r := by
  constructor
  · rintro ⟨p,q,hp,hq,cop,lp,lq,eq,F,R⟩
    exact ⟨p,q,hp,hq,cop,by rw [hk]; exact lp,by rw [hl]; exact lq,eq,
      exchange_transfer zx yt F,exchange_transfer ty xz R⟩
  rintro ⟨p,q,hp,hq,cop,lp,lq,eq,F,R⟩
  exact ⟨p,q,hp,hq,cop,by rw [← hk]; exact lp,by rw [← hl]; exact lq,eq,
    exchange_transfer xz ty F,exchange_transfer yt zx R⟩

theorem supported_round_trip (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) :
    (VaryingSeq X Y r ∧ VaryingSeq Y X r⁻¹ → SupportBlocks X Y a r) ∧
    (SupportBlocks X Y a r → OrdinarySeq X Y r ∧ OrdinarySeq Y X r⁻¹) := by
  obtain ⟨k,Z,hk,hz,xz,zx⟩ := supported_rows hx sx
  obtain ⟨l,T,hl,ht,yt,ty⟩ := supported_rows hy sy
  have hdiff : ∃ i j, Z i ≠ Z j := by
    obtain ⟨i,j,hij⟩ := diff
    obtain ⟨Φ,hΦ⟩ := zx
    exact ⟨i,j,fun e => hij (by rw [← hΦ,← hΦ,e])⟩
  have bridge := support_correspondence (r := r) hk hl xz zx yt ty
  constructor
  · rintro ⟨F,R⟩
    exact bridge.mpr ((varying_exchange hz ht hdiff hr).mp
      ⟨varying_transfer zx yt F,varying_transfer ty xz R⟩)
  intro h
  obtain ⟨F,R⟩ := (bridge.mp h).ordinary hz ht
  exact ⟨ordinary_transfer xz ty F,ordinary_transfer yt zx R⟩

theorem supported_ordinary (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) :
    OrdinarySeq X Y r ∧ OrdinarySeq Y X r⁻¹ ↔ SupportBlocks X Y a r := by
  obtain ⟨lo,hi⟩ := supported_round_trip hx hy sx sy diff hr
  exact ⟨fun h => lo ⟨h.1.varying,h.2.varying⟩,hi⟩

theorem supported_specified (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j) (hr : 0 < r)
    {A : Fin h → Space b} {B : Fin h → Space c} (ha : Admissible A) (hb : Admissible B) :
    SpecifiedSeq X Y A r ∧ SpecifiedSeq Y X B r⁻¹ ↔ SupportBlocks X Y a r := by
  obtain ⟨lo,hi⟩ := supported_round_trip hx hy sx sy diff hr
  exact ⟨fun h => lo ⟨h.1.varying ha,h.2.varying hb⟩,
    fun h => ⟨(hi h).1.specified A,(hi h).2.specified B⟩⟩

theorem supported_varying (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) :
    VaryingSeq X Y r ∧ VaryingSeq Y X r⁻¹ ↔ SupportBlocks X Y a r := by
  obtain ⟨lo,hi⟩ := supported_round_trip hx hy sx sy diff hr
  exact ⟨lo,fun h => ⟨(hi h).1.varying,(hi h).2.varying⟩⟩

end LieMemory
