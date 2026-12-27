import SupportSets
import InvariantOutput
import NormalizeReturn
import PreparedBound
import ProjectionReturn

noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I J G ι : Type} [Fintype I] [Fintype J] [Fintype G]
    [DecidableEq I] [DecidableEq J] [DecidableEq G]
    {X : ι → Sq I} {Y : ι → Sq J} {K : ι → Sq G}

/-- Preserve the very same physical channel on the normalized compression
of one auxiliary row. The compression need not commute with that row. -/
theorem compressed_row (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K)
    (Φ : CPTPMap (I × G) (J × G))
    (h : ∀ j, Φ.apply (X j ⊗ₖ K j) = Y j ⊗ₖ K j)
    (i : ι) : ∃ T : Sq G, IsQuantumState T ∧
      LinearMap.range T.mulVecLin = returnSpace X K i ∧ Φ.apply (X i ⊗ₖ T) = Y i ⊗ₖ T := by
  obtain ⟨P,hp,pp,pr⟩ := exists_return_projection (LinearMap.range (X i).mulVecLin)
  obtain ⟨S,hs,ss,sr⟩ := exists_return_projection (returnSpace X K i)
  have inv := invariant_output X Y K hx hk Φ h i P S pr ss
    (fun v => by rw [sr]; exact mem_returnSpace)
  have act : Φ.apply (X i ⊗ₖ (S * K i * S)) = Y i ⊗ₖ (S * K i * S) := by
    exact StateMixtures.product_return Φ.kraus (X i) P (Y i) (K i) S
      (hx i).1 (hx i).2 (hy i).2 (hk i).1 hp pp
      (return_projection_mul pp pr le_rfl) hs ss Φ.trace_preserving inv (h i)
  obtain ⟨α,norm,ran⟩ := normalize_return hs ss sr (hk i) (returnSpace_ne hx hc i) (returnSpace_le i)
  refine ⟨_,norm,ran,?_⟩
  rw [kronecker_smul,kronecker_smul,Φ.apply_smul,act]

variable [Fintype ι]

/-- The ambient dimension and the channel are unchanged. -/
theorem compress_catalyst (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K)
    (Φ : CPTPMap (I × G) (J × G))
    (h : ∀ j, Φ.apply (X j ⊗ₖ K j) = Y j ⊗ₖ K j) :
    ∃ T : ι → Sq G, (∀ i, IsQuantumState (T i)) ∧ Prepared X T ∧
      (∀ i, LinearMap.range (T i).mulVecLin = returnSpace X K i) ∧
      ∀ i, Φ.apply (X i ⊗ₖ T i) = Y i ⊗ₖ T i :=
  select_return hx hy hk hc Φ h (compressed_row hx hy hk hc Φ h)

theorem compressed_exact (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :
    ∃ T : ι → Sq G, (∀ i, IsQuantumState (T i)) ∧ Prepared X T ∧
      Exact (fun i => X i ⊗ₖ T i) (fun i => Y i ⊗ₖ T i) := by
  obtain ⟨Φ,f⟩ := h
  obtain ⟨T,ht,p,_,g⟩ := compress_catalyst hx hy hk hc Φ f
  exact ⟨T,ht,p,Φ,g⟩

theorem covers_source_power_iff (hx : ∀ i, IsQuantumState (X i)) {n : ℕ} (hn : 0 < n) :
    CoversSource (fun i => tensorPowerMat (X i) n) K ↔ CoversSource X K := by
  rw [covers_iff_prepared_inside (fun i => tensorPowerMat_isQuantumState (hx i) n),
    covers_iff_prepared_inside hx]
  simp only [prepared_source_power_iff hx hn]

theorem covered_block_compress (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K) {n m : ℕ} (hn : 0 < n) (h : fixedBlocks X Y K n m) :
    ∃ T : ι → Sq G, (∀ i, IsQuantumState (T i)) ∧ Prepared X T ∧ fixedBlocks X Y T n m := by
  obtain ⟨T,ht,p,g⟩ := compressed_exact
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) hk
    ((covers_source_power_iff hx hn).mpr hc) h
  exact ⟨T,ht,(prepared_source_power_iff hx hn).mp p,g⟩

theorem covered_block_repeat (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K) {n m : ℕ} (hn : 0 < n) (h : fixedBlocks X Y K n m) :
    ∃ c : ℕ, 0 < c ∧ ∀ a : ℕ, plainBlocks X Y (c+a*n) (a*m) := by
  obtain ⟨T,ht,p,g⟩ := covered_block_compress hx hy hk hc hn h
  exact prepared_power_blocks hx hy ht hn (prepared_source_power hx hn p) g

theorem covered_block_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : fixedBlocks X Y K n m) :
    ∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), (m:ℝ)/n ≤ r := by
  obtain ⟨T,ht,p,g⟩ := covered_block_compress hx hy hk hc hn h
  exact prepared_power_bound hx hy ht hn hm (prepared_source_power hx hn p) g

theorem covered_single_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :
    ∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), 1 ≤ r := by
  obtain ⟨T,ht,p,g⟩ := compressed_exact hx hy hk hc h
  exact prepared_plain_bound hx hy ht p g

end QuantumCommon
