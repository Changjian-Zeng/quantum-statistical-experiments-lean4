import PinDiffWord

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

variable {D : Type} [Fintype D] {S : E → Sq I} {F : D → Matrix Unit I ℂ}

def diffSum (S : E → Sq I) (F : D → Matrix Unit I ℂ) :
    E ⊕ D → Matrix (I ⊕ Unit) I ℂ :=
  Sum.elim (fun j => fromRows (S j) 0) (fun j => fromRows 0 (F j))

omit [Fintype I] [DecidableEq I] in
theorem diffRows_adj (A : Sq I) (B : Matrix Unit I ℂ) :
    (fromRows A B)ᴴ = fromCols Aᴴ Bᴴ := by
  ext i (j|j) : 1 <;> rfl

theorem diffSum_col (S : E → Sq I) (F : D → Matrix Unit I ℂ) :
    diffAdj (diffSum S F) 1 = diffAdj S 1 + diffAdj F 1 := by
  rw [diffAdj,Fintype.sum_sum_type]
  simp only [diffSum,Sum.elim_inl,Sum.elim_inr,Matrix.mul_one,diffRows_adj,
    conjTranspose_zero,fromCols_mul_fromRows,Matrix.zero_mul,zero_add,add_zero,diffAdj]

theorem diffSum_row (S : E → Sq I) (F : D → Matrix Unit I ℂ) (T : Sq I) :
    diffApply (diffSum S F) T = fromBlocks (diffApply S T) 0 0 (diffApply F T) := by
  rw [diffApply,Fintype.sum_sum_type]
  simp only [diffSum,Sum.elim_inl,Sum.elim_inr,diffRows_adj,conjTranspose_zero,
    fromRows_mul,mul_fromCols,Matrix.zero_mul,Matrix.mul_zero]
  ext (i|i) (j|j) : 1 <;> simp only [diffApply,Matrix.sum_apply,Matrix.add_apply,
    fromBlocks_apply₁₁,fromBlocks_apply₂₂,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    Matrix.zero_apply,Finset.sum_const_zero,add_zero,zero_add,fromRows_apply_inl,fromRows_apply_inr,
    fromCols_apply_inl,fromCols_apply_inr]

theorem diffSum_change {U : E → Sq I} {V : D → Matrix Unit I ℂ} {Z : Sq Unit}
    (l : ∀ j, U j * H = H * S j) (r : ∀ j, V j * H = Z * F j) :
    ∀ j, diffSum U V j * H = fromBlocks H 0 0 Z * diffSum S F j := by
  rintro (i|i) <;> simp only [diffSum,Sum.elim_inl,Sum.elim_inr,fromRows_mul,fromBlocks_mul_fromRows,
    Matrix.zero_mul,Matrix.mul_zero,l,r,zero_add,add_zero]

theorem diffSum_bound (g : diffApply S 1 ≤ exp b • (1:Sq I))
    (h : diffApply F 1 ≤ exp b • (1:Sq Unit)) :
    diffApply (diffSum S F) 1 ≤ exp b • (1:Sq (I ⊕ Unit)) := by
  rw [diffSum_row,Matrix.le_iff]
  convert blk_posSemidef (Matrix.le_iff.mp g) (Matrix.le_iff.mp h) using 1
  ext (i|i) (j|j) : 1 <;> simp [Matrix.one_apply,blk]

theorem diff_raw {T' : Sq O} {L : E → Matrix O I ℂ} (h : diffAdj K 1 = 1)
    (eq : ∀ j, L j * H = T' * K j)
    (row : diffApply L 1 ≤ exp b • (1:Sq O))
    (col : 0 < s → diffAdj L 1 ≤ exp a • (1:Sq I))
    (neg : s < 0 → exp a • (1:Sq I) ≤ diffAdj L 1)
    (cost : Signed s ((1-s)*a+s*b) (s*t)) :
    DiffForm (kraus_channel K (by simpa [diffAdj] using h)) H T' s t := by
  let W := fun j => L ((Fintype.equivFin E).symm j)
  have r : diffApply W 1 = diffApply L 1 := by
    rw [diffApply,← (Fintype.equivFin E).sum_comp]
    simp only [W,Equiv.symm_apply_apply,diffApply]
  have c : diffAdj W 1 = diffAdj L 1 := by
    rw [diffAdj,← (Fintype.equivFin E).sum_comp]
    simp only [W,Equiv.symm_apply_apply,diffAdj]
  have rw1 : diffApply W 1 ≤ exp b • (1:Sq O) := by rwa [r]
  have rw2 (p : 0 < s) : diffAdj W 1 ≤ exp a • (1:Sq I) := by rw [c]; exact col p
  have rw3 (p : s < 0) : exp a • (1:Sq I) ≤ diffAdj W 1 := by rw [c]; exact neg p
  exact ⟨W,a,b,fun j => eq _,rw1,rw2,rw3,cost⟩

end PinnedRates
#print axioms PinnedRates.diffRows_adj
#print axioms PinnedRates.diffSum
#print axioms PinnedRates.diffSum_col
#print axioms PinnedRates.diffSum_row
#print axioms PinnedRates.diffSum_change
#print axioms PinnedRates.diffSum_bound
#print axioms PinnedRates.diff_raw