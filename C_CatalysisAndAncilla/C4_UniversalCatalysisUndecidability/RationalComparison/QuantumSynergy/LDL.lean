import QuantumSynergy.LDLStep
import QuantumSynergy.FourSquares

/-! An exact rational Gram representation. At each elimination step,
four additional rows realize the positive pivot without taking a real
square root. -/
noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis Matrix Elimination

private theorem attach_pivot {n k : ℕ}
    (G : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hp : IsPD G) (hr : RatMat G)
    (B : Matrix (Fin k) (Fin n) ℂ) (rb : RatMat B) (eb : Bᴴ * B = remaining G) :
    ∃ W : Matrix (Fin (k+4)) (Fin (n+1)) ℂ, RatMat W ∧ Wᴴ * W = G := by
  obtain ⟨a, ha⟩ := hr 0 0
  obtain ⟨v, hv, gram⟩ := rat_square_vector (G 0 0) (pivot_pos G hp) ⟨a,ha.symm⟩
  let pad (i : Fin k) : Fin (n+1) → ℂ := Fin.cons 0 (B i)
  let e : Fin k ⊕ Fin 4 ≃ Fin (k+4) := finSumFinEquiv
  let W : Matrix (Fin (k+4)) (Fin (n+1)) ℂ := Matrix.of fun r j =>
    Sum.elim (fun i => pad i j) (fun l => v l * Elimination.row G j) (e.symm r)
  refine ⟨W, ?_, ?_⟩
  · intro r j
    obtain ⟨z, rfl⟩ := e.surjective r
    cases z with
    | inl i =>
      cases j using Fin.cases with
      | zero => exact ⟨0, by simp [W, pad]⟩
      | succ j => simpa [W, pad] using rb i j
    | inr l =>
      obtain ⟨c,hc⟩ := hv l
      obtain ⟨b,hb⟩ := rat_row G hr j
      exact ⟨c*b, by simp [W, ← hc, hb]⟩
  ext i j
  have pivot : (∑ l, star (v l * Elimination.row G i) * (v l * Elimination.row G j)) =
      star (Elimination.row G i) * G 0 0 * Elimination.row G j := by
    rw [← gram, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul]
    ring
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, pivot]
  cases i using Fin.cases with
  | zero => simp [pad, row_zero G hp, row_entry G hp]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [col_entry G hp]
      simp [pad, row_zero G hp]
    | succ j =>
      have aux := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) eb
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, remaining, Matrix.of_apply] at aux
      simp only [pad, Fin.cons_succ, aux, sub_add_cancel]

theorem rational_frame {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsPD G) (hr : RatMat G) :
    ∃ W : Matrix (Fin (4*n)) (Fin n) ℂ, RatMat W ∧ Wᴴ * W = G := by
  induction n with
  | zero =>
    refine ⟨0, fun _ j => Fin.elim0 j, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨B, rb, eb⟩ := ih (remaining G) (remaining_pos G hp) (rat_remaining G hp hr)
    rw [Nat.mul_succ]
    exact attach_pivot G hp hr B rb eb

end QuantumSynergy
