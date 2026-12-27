import FcbLRows

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

theorem drop_second (X : T → Sq I) (K : T → Sq H)
    (hy : ∀ i, (Y i).trace = 1) (j : ℕ) {s t : ℕ} (hlt : s ≤ t) :
    Exact (slotRow X Y K j t) (slotRow X Y K j s) :=
  exact_kron (exact_kron (exact_id (fun i => tensorPowerMat (X i) j))
    (discard_power Y hy hlt)) (exact_id K)

theorem slot_transfer (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (h : fixedBlocks X Y K a b) (n m j k t u d : ℕ)
    (he : n+j = a*d+k) (hle : m+u ≤ b*d+t) :
    Exact (fun i => tensorPowerMat (X i) n ⊗ₖ slotRow X Y K j t i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ slotRow X Y K k u i) := by
  have f := repeat_block (fixed_stable X Y K hx hy) h d
  have step : fixedBlocks X Y (slotRow X Y K k t) (a*d) (b*d) :=
    fixed_second f (fun i => tensorPowerMat (X i) k ⊗ₖ tensorPowerMat (Y i) t)
  refine exact_trans (append_first X Y K n j t).2 ?_
  rw [he]
  exact exact_trans (append_first X Y K (a*d) k t).1 <|
    exact_trans step <| exact_trans (append_second X Y K (b*d) k t).2 <|
    exact_trans (drop_second X K hy k hle) (append_second X Y K m k u).1

theorem slot_reverse (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (h : fixedBlocks Y X K b a) (n m j k t u d : ℕ)
    (he : n+j = a*d+k) (hle : b*d+t ≤ m+u) :
    Exact (fun i => tensorPowerMat (Y i) m ⊗ₖ slotRow X Y K k u i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ slotRow X Y K j t i) := by
  have f := repeat_block (fixed_stable Y X K hy hx) h d
  have step : fixedBlocks Y X (slotRow X Y K k t) (b*d) (a*d) :=
    fixed_second f (fun i => tensorPowerMat (X i) k ⊗ₖ tensorPowerMat (Y i) t)
  refine exact_trans ?_ (append_first X Y K n j t).1
  rw [he]
  exact exact_trans (append_second X Y K m k u).2 <|
    exact_trans (drop_second X K hy k hle) <|
    exact_trans (append_second X Y K (b*d) k t).1 <|
    exact_trans step (append_first X Y K (a*d) k t).2

theorem slot_prepare (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (h : fixedBlocks X Y K a b) (c : ℕ)
    (hc : Exact (fun i => tensorPowerMat (X i) c) K) (j : Fin a) :
    Exact (fun i => tensorPowerMat (X i) (c+2*a-1))
      (slotRow X Y K j.val (reserve b j)) := by
  have u := exact_trans (powers_pair X a c).1
    (exact_kron (exact_id (fun i => tensorPowerMat (X i) a)) hc)
  have v := exact_trans (exact_trans u h)
    (exact_kron (discard_power Y hy (reserve_le b j)) (exact_id K))
  have js := j.isLt
  rw [show c + 2*a - 1 = (a-1) + (a+c) by omega]
  refine exact_trans (powers_pair X (a-1) (a+c)).1 ?_
  refine exact_trans (exact_kron (discard_power X hx (show j.val ≤ a-1 by omega)) v) ?_
  refine (relabel_pair (Equiv.prodAssoc (Fin j.val → I) (Fin (reserve b j) → D) H)
    (slotRow X Y K j.val (reserve b j)) _ ?_).2
  intro i
  ext x y : 1
  simp [slotRow, kroneckerMap_apply, mul_assoc]

end FixedCatalystBridge
