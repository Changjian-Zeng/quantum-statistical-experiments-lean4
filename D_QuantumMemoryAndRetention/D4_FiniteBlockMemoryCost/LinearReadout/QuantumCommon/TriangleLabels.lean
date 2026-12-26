import QuantumCommon.TriangleDecode
import QuantumCommon.RiskLabels

/-! Composing a labelled instrument with a fixed two-dimensional output family. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ} {J F G T : Type} [Fintype J] [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype T]

theorem triangle_labels (K : J → Fin d → Fin d → Matrix (Fin 2) F ℂ)
    (w : J → Fin d → F → ℂ) (hk : ∀ j, instrumentComplete (K j) (w j)) :
    ∃ A : J → ((Fin d × Fin d) ⊕ Fin d) → Matrix (Fin 2) F ℂ,
      (∀ j, ∑ t, (A j t)ᴴ * A j t = 1) ∧ ∀ (I O : Type) [Fintype I] [Fintype O]
      (V : J → Fin d → Fin d → Matrix O (Fin 2) ℂ)
      (k : I → (J × (((Fin d × Fin d) × O) ⊕ Fin d)) → ℝ),
      (∀ j p q, (V j p q)ᴴ * V j p q = 1) → (∀ i t, 0 ≤ k i t) → (∀ t, ∑ i, k i t = 1) →
        ∃ M : J × ((Fin d × Fin d) ⊕ Fin d) → I → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ t i, (M t i).PosSemidef) ∧ (∀ t, ∑ i, M t i = 1) ∧
          ∀ (P : J → Matrix F F ℂ) (i : I),
            (∑ t, testRow (M t) (A t.1 t.2 * P t.1 * (A t.1 t.2)ᴴ) i) =
              ∑ t, k i t * riskLabel (fun j => bornLaw (P j) (K j) (w j) (V j)) t := by
  choose A ha hd using fun j => triangle_decode (K j) (w j) (hk j)
  refine ⟨A,ha,?_⟩
  intro I O instI instO V k hv hn hs
  choose M hm sm em using fun j => hd j I O (V j) (fun i t => k i (j,t))
    (hv j) (fun i t => hn i _) (fun t => hs _)
  refine ⟨fun t => M t.1 t.2,fun t => hm t.1 t.2,fun t => sm t.1 t.2,?_⟩
  intro P i
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => em j (P j) i

omit [Fintype G] in
theorem triangle_compose (B : J → Matrix F G ℂ) (A : J → T → Matrix (Fin 2) F ℂ)
    (hb : ∑ j, (B j)ᴴ * B j = 1) (ha : ∀ j, ∑ t, (A j t)ᴴ * A j t = 1) :
    ∑ t : J × T, (A t.1 t.2 * B t.1)ᴴ * (A t.1 t.2 * B t.1) = 1 := by
  rw [Fintype.sum_prod_type, ← hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (t) : (A j t * B j)ᴴ * (A j t * B j) =
      (B j)ᴴ * ((A j t)ᴴ * A j t * B j) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [he]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, ha, Matrix.one_mul]

omit [DecidableEq F] in
theorem triangle_state (B : J → Matrix F G ℂ) (hb : ∑ j, (B j)ᴴ * B j = 1)
    (P : Matrix G G ℂ) (hp : IsQuantumState P) :
    (∀ j, (B j * P * (B j)ᴴ).PosSemidef) ∧ ∑ j, (B j * P * (B j)ᴴ).trace.re = 1 := by
  refine ⟨fun j => hp.1.mul_mul_conjTranspose_same (B j),?_⟩
  have he (j) : (B j * P * (B j)ᴴ).trace = ((B j)ᴴ * B j * P).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  simp only [he, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hb,
    Matrix.one_mul, hp.2, Complex.one_re]

end QuantumCommon
