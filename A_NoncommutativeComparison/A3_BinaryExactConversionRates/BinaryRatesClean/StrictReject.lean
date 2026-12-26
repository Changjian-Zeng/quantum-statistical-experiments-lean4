import DualExistence

noncomputable section
namespace ArcOrder
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O} {p : Fin 2 → ℝ}

def SharpReject (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (p : Fin 2 → ℝ) : Prop :=
  ∃ (T : Fin 2 → Sq O) (H : Sq I), (∀ i, (T i).PosDef) ∧ H.IsHermitian ∧
    (testSum Z p T - H ⊗ₖ (1 : Sq O)).PosDef ∧ score T B < H.trace.re

theorem sharp_iff (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hp : ∀ i, 0 ≤ p i) : SharpReject Z B p ↔ Reject Z B p := by
  constructor
  · rintro ⟨T,H,t,h,r,e⟩
    exact ⟨T,H,fun i => (t i).posSemidef,h,r.posSemidef,e⟩
  rintro ⟨T,H,t,h,r,e⟩
  let d := (H.trace.re - score T B) / ((Fintype.card I : ℝ) + 3)
  have hd : 0 < d := div_pos (sub_pos.mpr e) (by positivity)
  have hc : 0 < (d : ℂ) := by exact_mod_cast hd
  have dO : ((d : ℂ) • (1 : Sq O)).PosDef := PosDef.one.smul hc
  have dI : ((d : ℂ) • (1 : Sq I)).PosDef := PosDef.one.smul hc
  let V := fun _ : Fin 2 => (d : ℂ) • (1 : Sq O)
  refine ⟨fun i => V i + T i, H - (d : ℂ) • (1 : Sq I),
    fun i => dO.add_posSemidef (t i), h.sub dI.1, ?_, ?_⟩
  · have a : (testSum Z p V).PosSemidef := by
      apply Matrix.nonneg_iff_posSemidef.mp
      apply Finset.sum_nonneg
      intro i _
      have w : 0 ≤ (p i : ℂ) := by exact_mod_cast hp i
      exact (((hz i).1.transpose.kronecker dO.posSemidef).smul w).nonneg
    have b : testSum Z p (fun i => V i + T i) = testSum Z p V + testSum Z p T := by
      simp only [testSum, kronecker_add, smul_add, Finset.sum_add_distrib]
    have c : (H - (d : ℂ) • (1 : Sq I)) ⊗ₖ (1 : Sq O) =
        H ⊗ₖ (1 : Sq O) - (d : ℂ) • (1 : Sq (I × O)) := by
      rw [← one_kronecker_one, ← smul_kronecker]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kronecker_apply, Matrix.sub_apply, sub_mul]
    rw [b, c, show testSum Z p V + testSum Z p T -
        (H ⊗ₖ (1 : Sq O) - (d : ℂ) • (1 : Sq (I × O))) =
        (d : ℂ) • (1 : Sq (I × O)) +
          (testSum Z p V + (testSum Z p T - H ⊗ₖ (1 : Sq O))) by abel]
    exact (PosDef.one.smul hc).add_posSemidef (a.add r)
  · have w : d * ((Fintype.card I : ℝ) + 3) = H.trace.re - score T B :=
      div_mul_cancel₀ _ (by positivity)
    have a : score (fun i => V i + T i) B = 2*d + score T B := by
      simp only [score, V, add_mul, Matrix.smul_mul, one_mul, trace_add, trace_smul,
        fun i => (hy i).2, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
    rw [a, trace_sub, trace_smul, trace_one, smul_eq_mul, Complex.sub_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      zero_mul, sub_zero]
    linarith

end ArcOrder
#print axioms ArcOrder.SharpReject
#print axioms ArcOrder.sharp_iff
