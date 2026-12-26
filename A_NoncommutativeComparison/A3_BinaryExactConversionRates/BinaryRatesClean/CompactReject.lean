import BlockReject
import WordAlgebra

noncomputable section
namespace ArcOrder
open QuantumCommon QCert BlockDiagMemory WordFixed

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

def compressedTests (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) : Set ℝ :=
  {x | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = (b : ℝ)/a ∧ ∀ k : ℕ, 0 < k →
    Reject (WordFixed.compressed Z (a*k)) (WordFixed.compressed B (b*k)) (fun _ => 1)}

theorem reject_dimensions (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (n m : ℕ) :
    Fintype.card (PairClass I n) ≤ (n+1)^(Fintype.card I ^ 2) ∧
    Fintype.card (PairClass O m) ≤ (m+1)^(Fintype.card O ^ 2) ∧
    Fintype.card (PairClass I n × PairClass O m) ≤
      (n+1)^(Fintype.card I ^ 2) * (m+1)^(Fintype.card O ^ 2) := by
  rw [Fintype.card_prod]
  exact ⟨card_pairClass I n, card_pairClass O m,
    Nat.mul_le_mul (card_pairClass I n) (card_pairClass O m)⟩

include hz hy

theorem reject_compressed (n m : ℕ) (p : Fin 2 → ℝ) :
    Reject (WordFixed.compressed Z n) (WordFixed.compressed B m) p ↔
      Reject (fcBlock Z n) (fcBlock B m) p := by
  obtain ⟨u,v,h⟩ := word_exact Z n
  obtain ⟨s,t,g⟩ := word_exact B m
  rw [reject_iff (h hz) (g hy), reject_iff (fcBlock_state hz n) (fcBlock_state hy m)]
  apply not_congr
  exact ⟨fun e => fcFits_post (fcFits_pre u e) t, fun e => fcFits_post (fcFits_pre v e) s⟩

theorem compressed_eq : compressedTests Z B = blockTests Z B := by
  ext x
  constructor
  · rintro ⟨a,b,ha,hb,e,g⟩
    exact ⟨a,b,ha,hb,e,fun k hk => (reject_compressed hz hy _ _ _).mp (g k hk)⟩
  · rintro ⟨a,b,ha,hb,e,g⟩
    exact ⟨a,b,ha,hb,e,fun k hk => (reject_compressed hz hy _ _ _).mpr (g k hk)⟩

theorem compressed_criterion {R : ℝ} :
    StrictAt Z B R ↔ R ∈ lowerBounds (compressedTests Z B) := by
  rw [compressed_eq hz hy, block_criterion hz hy]

end ArcOrder
#print axioms ArcOrder.compressedTests
#print axioms ArcOrder.reject_dimensions
#print axioms ArcOrder.reject_compressed
#print axioms ArcOrder.compressed_eq
#print axioms ArcOrder.compressed_criterion
