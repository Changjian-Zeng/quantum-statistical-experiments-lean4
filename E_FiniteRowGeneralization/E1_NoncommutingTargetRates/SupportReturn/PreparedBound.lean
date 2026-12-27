import SharedBlocks
import QuantumCommon.SignedBound

/-! A finite preparation is paid for once, irrespective of the number of
uses of a product-return channel. All rows use the same channel. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker

variable {ι I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] {X : ι → Sq I} {Y : ι → Sq J} {K : ι → Sq L}
    {n m : ℕ}

/-- Each of the preparation slots can be supplied by a whole source block. -/
theorem prepared_source_power (hx : ∀ i, IsQuantumState (X i)) (hn : 0 < n)
    (hp : Prepared X K) : Prepared (fun i => tensorPowerMat (X i) n) K := by
  obtain ⟨t,ht,h⟩ := hp
  have hd := discard_power X (fun i => (hx i).2) (Nat.le_mul_of_pos_right t hn)
  obtain ⟨Φ,e⟩ := exact_trans hd h
  refine ⟨t,ht,?_⟩
  apply (common_relabel_iff (flatWord I t n) (Equiv.refl L)
    (fun i => tensorPowerMat (tensorPowerMat (X i) n) t) K).mpr
  refine ⟨Φ,fun i => ?_⟩
  dsimp only at e ⊢
  rw [← tensor_flatten,e]
  rfl

/-- Grouping a positive number of copies preserves finite preparation in
both directions. -/
theorem prepared_source_power_iff (hx : ∀ i, IsQuantumState (X i)) (hn : 0 < n) :
    Prepared (fun i => tensorPowerMat (X i) n) K ↔ Prepared X K := by
  refine ⟨?_,prepared_source_power hx hn⟩
  rintro ⟨t,ht,Φ,e⟩
  refine ⟨t*n,Nat.mul_pos ht hn,relabel (flatWord I t n) (Equiv.refl L) Φ,fun i => ?_⟩
  dsimp only at e ⊢
  rw [tensor_flatten,relabel_apply,e]
  rfl

theorem prepared_plain_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hp : Prepared X K)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :
    ∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), 1 ≤ r :=
  fun _ hr => prepared_return_bound hx hy hk hp h hr

/-- The preparation length is independent of the repetition count. -/
theorem prepared_power_blocks (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hn : 0 < n) (hp : Prepared (fun i => tensorPowerMat (X i) n) K)
    (h : Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ K i)) :
    ∃ c : ℕ, 0 < c ∧ ∀ a : ℕ, plainBlocks X Y (c+a*n) (a*m) := by
  obtain ⟨t,ht,g⟩ := prepared_return_blocks
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) hk hp h
  refine ⟨t*n,Nat.mul_pos ht hn,fun a => ?_⟩
  rw [Nat.add_comm,← Nat.add_mul]
  obtain ⟨Φ,e⟩ := g a
  refine ⟨relabel (flatWord I (a+t) n) (flatWord J a m) Φ,fun i => ?_⟩
  dsimp only at e ⊢
  rw [tensor_flatten,relabel_apply,e,tensor_flatten]

/-- Any upper bound on ordinary slopes bounds each prepared return block,
including when the ordinary supremum is not attained. -/
theorem prepared_power_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hn : 0 < n) (_hm : 0 < m) (hp : Prepared (fun i => tensorPowerMat (X i) n) K)
    (h : Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ K i)) :
    ∀ r ∈ upperBounds (blockSlopes (plainBlocks X Y)), (m : ℝ) / n ≤ r := by
  obtain ⟨c,hc,g⟩ := prepared_power_blocks hx hy hk hn hp h
  intro r hr
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  by_contra! lt
  obtain ⟨a,ha⟩ := exists_nat_gt (r*c/((m : ℝ)-r*n))
  have hv := (div_lt_iff₀ (sub_pos.mpr lt)).mp ha
  have hp' : 0 < c+a*n := Nat.add_pos_left hc _
  have hu := (div_le_iff₀ (Nat.cast_pos.mpr hp' : (0 : ℝ) < _)).mp
    (hr ⟨_,_,hp',g a,rfl⟩)
  push_cast at hu
  linarith

end QuantumCommon
