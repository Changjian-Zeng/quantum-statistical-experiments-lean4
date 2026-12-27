import NxHighSplit
import NxSelectRare

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

theorem high_rare_part (M : Fin m → Sq D) (P : Sq D) (e : Fin n ↪ Fin m)
    (R : Finset (Fin m)) (hr : R.card ≤ l) (h : ∀ j, e j ∉ R → P * M (e j) = M (e j)) :
    RareProj P n l * SlotTensor (M ∘ e) = SlotTensor (M ∘ e) := by
  let A := univ.filter (fun j => e j ∈ R)
  have he : A.map e ⊆ R := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  have ha : A.card ≤ l := by
    rw [← card_map e]
    exact (card_le_card he).trans hr
  exact rare_fix P _ l A ha (fun j hj => h j (fun hj' =>
    hj (mem_filter.mpr ⟨mem_univ _,hj'⟩)))

scoped notation "HighGate" => (fun {m s n : ℕ} {S : Finset (Fin m)}
    {D : Type} [Fintype D] [DecidableEq D]
    (u : HighSplit S s n) (P V : Sq D) (l : ℕ) =>
  Matrix.submatrix (RareProj (V-P) s l ⊗ₖ RareProj V n l)
    (HighSplit.word u D) (HighSplit.word u D))

theorem HighSplit.rare_mode (u : HighSplit S s n) (w : HighPair P V) (i : T)
    (R : Finset (Fin m)) (hr : R.card ≤ l) :
    HighGate u P (V i) l * (OccupQ P S * RestMode (V i) R) = OccupQ P S * RestMode (V i) R := by
  let M := fun j : Fin m => (if j ∈ S then 1-P else 1) * (if j ∈ R then 1 else V i)
  have he : OccupQ P S * RestMode (V i) R = SlotTensor M := slot_tensor_mul _ _
  have hl : RareProj (V i-P) s l * SlotTensor (M ∘ u.sel) = SlotTensor (M ∘ u.sel) := by
    refine high_rare_part _ _ _ R hr (fun j hj => ?_)
    unfold M
    rw [ite_eq_left (show u.sel j ∈ S from u.left j),ite_eq_right hj,← Matrix.mul_assoc,w.test_hit]
  have ht : RareProj (V i) n l * SlotTensor (M ∘ u.rest) = SlotTensor (M ∘ u.rest) := by
    refine high_rare_part _ _ _ R hr (fun j hj => ?_)
    unfold M
    rw [ite_eq_right (show u.rest j ∉ S from u.right j),ite_eq_right hj,Matrix.one_mul,w.square]
  rw [he,u.tensor M]
  dsimp only
  rw [submatrix_mul_equiv,← mul_kronecker_mul,hl,ht]

theorem HighSplit.rare (u : HighSplit S s n) (w : HighPair P V) (i : T) (l : ℕ) :
    HighGate u P (V i) l * (OccupQ P S * RareProj (V i) m l) = OccupQ P S * RareProj (V i) m l := by
  rw [← Matrix.mul_assoc,← sub_eq_zero,← Matrix.sub_mul]
  apply select_rare_zero
  apply select_rare_ker
  intro R hr
  rw [Matrix.sub_mul,Matrix.mul_assoc,u.rare_mode w i R hr,sub_self]

end NoncommutingTargetRates
