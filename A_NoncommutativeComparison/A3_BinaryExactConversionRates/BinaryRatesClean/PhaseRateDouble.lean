import PhaseRateCone

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {S W : Sq G} {n : ℕ}

theorem emit_double {σ A T : Sq G} {c : ℝ}
    (h : Emits X 1 (σ ⊗ₖ σ) ((A ⊗ₖ A) - c • (T ⊗ₖ T))) :
    Emits X 1 (tensorPowerMat σ 2) (tensorPowerMat A 2 - c • tensorPowerMat T 2) := by
  have e (B : Sq G) : tensorPowerMat B 2 =
      (B ⊗ₖ B).submatrix (finTwoArrowEquiv G) (finTwoArrowEquiv G) := by
    ext x y : 1
    rw [tensorPowerMat_apply,Fin.prod_univ_two]
    rfl
  rw [e σ,e A,e T]
  exact emit_relabel h (finTwoArrowEquiv G)

omit [Fintype G] [DecidableEq G] in
theorem tensor_scaled (a : ℝ) (A : Sq G) (n : ℕ) :
    tensorPowerMat (a • A) n = a^n • tensorPowerMat A n := by
  ext x y : 1
  simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]

theorem emit_pad (hx : ∀ i, IsQuantumState (X i)) (h : Emits X n S W) :
    Emits X (n+1) S W := by
  obtain ⟨c,hc,Φ,f,p⟩ := h
  have q : Exact (fcBlock X n) (fun i => Φ.apply (fcBlock X n i)) := ⟨Φ,fun _ => rfl⟩
  obtain ⟨U,u⟩ := exact_trans (discard_power X (fun i => (hx i).2) (Nat.le_succ n)) q
  refine ⟨c,hc,U,?_,?_⟩
  · exact (u 1).trans f
  · exact (congrArg (fun M => c • M) (u 0)).trans p

end ArcRates
#print axioms ArcRates.emit_double
#print axioms ArcRates.tensor_scaled
#print axioms ArcRates.emit_pad