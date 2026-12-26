import QuantumCommon.DecisionProduct
import QuantumCommon.TriangleRead

/-! Read out a fixed product instrument with two private symbols and a residual test. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {F G T : Type} [Fintype F] [Fintype G] [Fintype T] [DecidableEq F] [DecidableEq G]

private theorem decision_sum {G I : Type} [Fintype G] (M : I → Matrix (Fin 2) (Fin 2) ℂ)
    (X : G → Matrix (Fin 2) (Fin 2) ℂ) {Y : Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ}
    (h : ∑ g, X g = (a : ℂ) • Y) (i : I) :
    ∑ g, testRow M (X g) i = a * testRow M Y i := by
  unfold testRow
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, h, Matrix.mul_smul, trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem decision_output (A : T → Matrix (Fin 2) F ℂ) (ha : ∑ t, (A t)ᴴ * A t = 1)
    (E : Fin 3 → Matrix G G ℂ) (he : ∀ r, (E r).PosSemidef) (hs : ∑ r, E r = 1) :
    ∃ B : Fin 3 × T × G → Matrix (Fin 2) (F × G) ℂ, (∑ l, (B l)ᴴ * B l = 1) ∧
      ∀ (I : Type) [Fintype I] (M : T → I → Matrix (Fin 2) (Fin 2) ℂ)
        (k : I → Fin 2 → ℝ), (∀ t i, (M t i).PosSemidef) → (∀ t, ∑ i, M t i = 1) →
        (∀ i t, 0 ≤ k i t) → (∀ t, ∑ i, k i t = 1) →
      ∃ L : Fin 3 × T × G → I → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ l i, (L l i).PosSemidef) ∧ (∀ l, ∑ i, L l i = 1) ∧
        ∀ (P : Matrix F F ℂ) (S : Matrix G G ℂ), IsQuantumState P → IsQuantumState S →
          ∀ i, (∑ l, testRow (L l) (B l * (P ⊗ₖ S) * (B l)ᴴ) i) =
            testRow E S 0 * k i 0 + testRow E S 1 * k i 1 +
              testRow E S 2 * (∑ t, testRow (M t) (A t * P * (A t)ᴴ) i) := by
  obtain ⟨B,hb,h⟩ := decision_product A ha E he hs
  refine ⟨B,hb,?_⟩
  intro I inst M k hm sm hk sk
  choose C hc sc ec using fun j => triangle_private (fun i => k i j)
    (fun i => hk i j) (sk j)
  let N : Fin 3 → T → I → Matrix (Fin 2) (Fin 2) ℂ :=
    ![fun _ => C 0, fun _ => C 1, M]
  refine ⟨fun l => N l.1 l.2.1, ?_, ?_, ?_⟩
  · rintro ⟨r,t,g⟩ i
    fin_cases r
    · exact hc 0 i
    · exact hc 1 i
    · exact hm t i
  · rintro ⟨r,t,g⟩
    fin_cases r
    · exact sc 0
    · exact sc 1
    · exact sm t
  intro P S hp hS i
  let X := fun t => A t * P * (A t)ᴴ
  have ht : ∑ t, (X t).trace.re = 1 := by
    have he' (t) : (X t).trace = ((A t)ᴴ * A t * P).trace := by
      unfold X
      rw [trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [he']
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ha, Matrix.one_mul, hp.2,
      Complex.one_re]
  have hd (j) : ∑ t, testRow (C j) (X t) i = k i j := by
    simp_rw [ec]
    rw [← Finset.mul_sum, ht, mul_one]
  have hr (r : Fin 3) :
      (∑ t, ∑ g, testRow (N r t) (B (r,t,g) * (P ⊗ₖ S) * (B (r,t,g))ᴴ) i) =
        testRow E S r * ∑ t, testRow (N r t) (X t) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ =>
      decision_sum (N r t) (fun g => B (r,t,g) * (P ⊗ₖ S) * (B (r,t,g))ᴴ) (h P S hS.1 r t) i
  simp only [Fintype.sum_prod_type, hr]
  rw [Fin.sum_univ_three]
  change testRow E S 0 * (∑ t, testRow (C 0) (X t) i) +
    testRow E S 1 * (∑ t, testRow (C 1) (X t) i) +
    testRow E S 2 * (∑ t, testRow (M t) (X t) i) = _
  rw [hd, hd]

end QuantumCommon
