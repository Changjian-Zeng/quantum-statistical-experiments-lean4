import ReverseRows

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem scaled_kraus (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    {n : ℕ} {r : ℝ} (a : FcAt (fcBlock (reverseRows Z) n) (fcBlock (reverseRows Y) n) {1} r) :
    let X := WordFixed.compressed Z n
    let B := WordFixed.compressed Y n
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
      (K : E → Matrix (PairClass G n) (PairClass I n) ℂ),
      Fintype.card E ≤ (n+1)^(Fintype.card I ^ 2) * (n+1)^(Fintype.card G ^ 2) ∧
      (∑ e, (K e)ᴴ * K e = 1) ∧ (∑ e, K e * X 0 * (K e)ᴴ = B 0) ∧
      (∑ e, K e * X 1 * (K e)ᴴ ≤ Real.exp r • B 1) := by
  intro X B
  rw [← reverse_block,← reverse_block] at a
  obtain ⟨_,Ψ,h⟩ := fcAt_transport (reverse_exact (word_exact Z n).2.1)
    (reverse_exact (word_exact Y n).1) a
  have h₀ : Ψ.apply (X 0) ≤ B 0 := by
    simpa [fcMass,reverseRows] using (loewnerLE_iff_le _ _).mp (h 1)
  have h₁ : exp (-r) • Ψ.apply (X 1) ≤ B 1 := by
    have q := (loewnerLE_iff_le _ _).mp (h 0)
    simp only [fcMass,Finset.mem_singleton,ite_eq_right zero_ne_one,Complex.coe_smul] at q
    exact q
  have e₀ : Ψ.apply (X 0) = B 0 := by
    have u : (B 0).trace = 1 := ((word_exact Y n).2.2 hy 0).2
    have v : (Ψ.apply (X 0)).trace = 1 := (Ψ.apply_isQuantumState ((word_exact Z n).2.2 hz 0)).2
    have q := (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one (Matrix.le_iff.mp h₀))
    rw [Matrix.trace_sub,u,v,sub_self,Complex.zero_re,Complex.ofReal_zero,zero_smul] at q
    exact le_antisymm h₀ (sub_nonpos.mp q)
  have e₁ := smul_le_smul_of_nonneg_left h₁ (exp_pos r).le
  rw [smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul] at e₁
  have : Nonempty (PairClass I n) := Fintype.card_pos_iff.mp (word_card_pos hz n)
  obtain ⟨Φ,len,eq⟩ := (winKrausCount_least Ψ).1
  refine ⟨Fin Φ.krausLen,inferInstance,inferInstance,Fin.pos_iff_nonempty.mp (winKraus_pos Φ),
    Φ.kraus,?_,Φ.trace_preserving,(eq _).trans e₀,(eq _).le.trans e₁⟩
  rw [Fintype.card_fin,len]
  apply ((winKrausCount_le Ψ).trans (min_le_left _ _)).trans
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (card_pairClass I n) (card_pairClass G n)

end AnchorLift
#print axioms AnchorLift.scaled_kraus
