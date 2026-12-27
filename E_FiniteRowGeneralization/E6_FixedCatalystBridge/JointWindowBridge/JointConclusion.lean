import JointReversible
import JointExponent
import JointMemory

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {d f h b c : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {r ε : ℝ} {a : Fin h}

/-- The same two ordinary channels serve as the integer witness in each domain. -/
theorem common_blocks (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) (a : Fin h) (he : 0 < ε)
    {A : Fin h → Space b} {B : Fin h → Space c} (ha : Admissible A) (hb : Admissible B) :
    (PulseAgreement X Y a ε r ↔ ExchangeBlocks X Y r) ∧
    (OrdinarySeq X Y r ∧ OrdinarySeq Y X r⁻¹ ↔ ExchangeBlocks X Y r) ∧
    (SpecifiedSeq X Y A r ∧ SpecifiedSeq Y X B r⁻¹ ↔ ExchangeBlocks X Y r) ∧
    (VaryingSeq X Y r ∧ VaryingSeq Y X r⁻¹ ↔ ExchangeBlocks X Y r) ∧
    (ExchangeBlocks X Y r → ∀ i j, exponent X i = exponent Y j) :=
  ⟨pulse_exchange hx hy diff hr a he,ordinary_exchange hx hy diff hr,
    specified_exchange hx hy diff hr ha hb,varying_exchange hx hy diff hr,
    fun ex => ex.same_exponent hx hy⟩

theorem supported_memory (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (e : SupportBlocks X Y a r) :
    ∃ (k l : ℕ) (Z : Fin h → Space k) (T : Fin h → Space l),
      k = (X a).rank ∧ l = (Y a).rank ∧
      (∀ i, IsFaithfulState (Z i)) ∧ (∀ i, IsFaithfulState (T i)) ∧
      Exact X Z ∧ Exact Z X ∧ Exact Y T ∧ Exact T Y ∧ ExchangeBlocks Z T r ∧
      (∀ i j, exponent Z i = exponent T j) ∧
      ∀ aux, Uniform X aux (exponent Z a) ∧ Uniform Y aux (exponent Z a) := by
  obtain ⟨k,Z,hk,hz,xz,zx⟩ := supported_rows hx sx
  obtain ⟨l,T,hl,ht,yt,ty⟩ := supported_rows hy sy
  have ex := (support_correspondence hk hl xz zx yt ty).mp e
  refine ⟨k,l,Z,T,hk,hl,hz,ht,xz,zx,yt,ty,ex,ex.same_exponent hz ht,fun aux =>
    ⟨equivalent_uniform xz zx (faithful_memory hz a aux),?_⟩⟩
  rw [ex.same_exponent hz ht a a]
  exact equivalent_uniform yt ty (faithful_memory ht a aux)

theorem reciprocal_blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hr : 0 < r) (forward : VaryingSeq X Y r) (reverse : VaryingSeq Y X r⁻¹) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
      p ≤ (X a).rank - 1 ∧ q ≤ (Y a).rank - 1 ∧ r = (p:ℝ)/q ∧
      Exact (copies X q) (copies Y p) ∧ Exact (copies Y p) (copies X q) :=
  (supported_varying hx hy sx sy diff hr).mp ⟨forward,reverse⟩

end LieMemory
