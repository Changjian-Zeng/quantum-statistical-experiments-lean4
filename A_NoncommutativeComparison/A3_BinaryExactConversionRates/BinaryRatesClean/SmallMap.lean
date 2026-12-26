import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

theorem meet_dim (u : Charts Z) : Fintype.card u.F ≤ Fintype.card I :=
  u.size

theorem small_map (hz : ∀ i, IsQuantumState (Z i)) (_hy : ∀ i, IsQuantumState (B i))
    (g : Exact Z B) (n : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E)
      (K : E → Matrix (PairClass O n) (PairClass I n) ℂ),
      Fintype.card E ≤ (n+1)^(Fintype.card I^2 + Fintype.card O^2) ∧
      (∑ e, (K e)ᴴ * K e = 1) ∧
      ∀ i, ∑ e, K e * WordFixed.compressed Z n i * (K e)ᴴ = WordFixed.compressed B n i := by
  have : Nonempty (PairClass I n) := by
    by_contra! h
    have t := ((word_exact Z n).2.2 hz 0).2
    simp [Matrix.trace] at t
  obtain ⟨Ψ, hΨ⟩ := exact_trans (word_exact Z n).2.1
    (exact_trans (exact_power g n) (word_exact B n).1)
  obtain ⟨Φ, len, eq⟩ := (winKrausCount_least Ψ).1
  refine ⟨Fin Φ.krausLen, inferInstance, Fin.pos_iff_nonempty.mp (winKraus_pos Φ),
    Φ.kraus, ?_, Φ.trace_preserving, fun i => (eq _).trans (hΨ i)⟩
  rw [Fintype.card_fin, len, pow_add]
  apply ((winKrausCount_le Ψ).trans (min_le_left _ _)).trans
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (card_pairClass I n) (card_pairClass O n)

end ArcOrder
#print axioms ArcOrder.meet_dim
#print axioms ArcOrder.small_map
