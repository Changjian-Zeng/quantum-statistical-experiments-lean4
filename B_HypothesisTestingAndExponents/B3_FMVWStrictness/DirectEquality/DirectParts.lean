import DirectScale
import QuantumSpectral.PhaseFilter

/-! Finite homogeneous expansion with a uniform coefficient estimate
obtained from a finite sample of each phase orbit. -/
namespace QuantumSpectral
open Polynomial

private theorem circle_coeff {N : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ N)
    (B : ℝ) (hb : 0 ≤ B) (h : ∀ c : ℂ, ‖c‖ = 1 → ‖p.eval c‖ ≤ B)
    (j : ℕ) : ‖p.coeff j‖ ≤ B := by
  by_cases hj : N < j
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj), norm_zero]
    exact hb
  let q : Unit → Fin (N+1) := fun _ => ⟨j, Nat.lt_succ_of_le (le_of_not_gt hj)⟩
  let a := fun i : Unit → Fin (N+1) => p.coeff (i ()).val
  let z := fun _ : Unit => (1 : ℂ)
  have sample (w : Unit → ℂ) :
      ∑ i, a i * monomialAt N i w = p.eval (w ()) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),
      ← Fin.sum_univ_eq_sum_range (fun k => p.coeff k * w () ^ k),
      ← (Equiv.funUnique Unit (Fin (N+1))).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [monomialAt, Fintype.prod_unique]
    rfl
  have bound (w : Unit → ℂ) (hw : ∀ i, ‖w i‖ = ‖z i‖) :
      ‖∑ i, a i * monomialAt N i w‖ ≤ B := by
    rw [sample]
    exact h _ (by simpa [z] using hw ())
  simpa [a, q, monomialAt, z] using phase_bound a q z B bound

theorem radial_poly_parts {m : ℕ} {f : Space m → ℂ} (hf : Poly f) :
    ∃ N : ℕ, ∃ u : ℕ → Space m → ℂ, (∀ j, Homogeneous j (u j)) ∧
      (∀ j, N < j → ∀ Z, u j Z = 0) ∧
      (∀ (c : ℂ) Z, f (c • Z) = ∑ j ∈ Finset.range (N+1), c^j * u j Z) ∧
      (∀ Z : Space m, ∀ C : ℝ, 0 ≤ C →
        (∀ c : ℂ, ‖c‖ = 1 → ‖f (c • Z)‖ ≤ C) → ∀ j, ‖u j Z‖ ≤ C) := by
  obtain ⟨p, hp, hg, N, hn⟩ := ray_polynomial hf
  refine ⟨N, fun j Z => (p Z).coeff j, hg,
    fun j hj Z => coeff_eq_zero_of_natDegree_lt ((hn Z).trans_lt hj), ?_, ?_⟩
  · intro c Z
    rw [← hp, eval_eq_sum_range' (Nat.lt_succ_of_le (hn Z))]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro Z C hC h
    exact circle_coeff (p Z) (hn Z) C hC (fun c hc => by rw [hp]; exact h c hc)

end QuantumSpectral

#print axioms QuantumSpectral.circle_coeff
#print axioms QuantumSpectral.radial_poly_parts
