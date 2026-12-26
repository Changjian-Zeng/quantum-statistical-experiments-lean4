import QuantumSpectral.PhaseFilter
import QuantumSpectral.Homogeneous
import QuantumSpectral.AbsorbPowers

/-! Coefficient bounds on the circle and removal of linear losses. -/
namespace QuantumSpectral
open Filter

theorem circle_coefficient {n j : ℕ} (a : ℕ → ℂ) (hj : j ≤ n) {b : ℝ}
    (h : ∀ c : ℂ, ‖c‖ = 1 → ‖∑ i ∈ Finset.range (n+1), c^i * a i‖ ≤ b) :
    ‖a j‖ ≤ b := by
  let f (p : Unit → Fin (n+1)) := a (p ()).val
  let q : Unit → Fin (n+1) := fun _ => ⟨j, Nat.lt_succ_of_le hj⟩
  have bound (w : Unit → ℂ) (hw : ∀ i, ‖w i‖ = ‖(1 : ℂ)‖) :
      ‖∑ p, f p * monomialAt n p w‖ ≤ b := by
    rw [← (Equiv.funUnique Unit (Fin (n+1))).symm.sum_comp]
    have t := h (w ()) (by simpa using hw ())
    rw [← Fin.sum_univ_eq_sum_range (fun i => w () ^ i * a i)] at t
    refine le_trans (le_of_eq (congrArg norm ?_)) t
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [monomialAt, Fintype.prod_unique, mul_comm]
    rfl
  simpa [f, q, monomialAt] using phase_bound f q (fun _ => 1) b bound

theorem linear_power_bound {x b : ℝ} (hb : 0 ≤ b) (N : ℕ)
    (h : ∀ k : ℕ, x^k ≤ (↑(N*k+1) : ℝ) * b^k) : x ≤ b := by
  by_contra! bad
  obtain ⟨u, hu, hx⟩ := exists_between bad
  obtain ⟨q, hq, hqu⟩ := exists_between hu
  obtain ⟨k, hk, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventual_power_le (hb.trans_lt hq) hqu 1 ((N : ℝ) + 1))).exists
  apply (pow_lt_pow_left₀ hx (hb.trans hu.le) hk.ne').not_ge
  refine (h k).trans (le_trans ?_ he)
  apply mul_le_mul _ (pow_le_pow_left₀ hb hq.le k) (pow_nonneg hb k) (by positivity)
  push_cast
  rw [pow_one]
  linarith only [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]

/-- Without circular symmetry the homogeneous tests can miss a separating
polynomial even in one dimension. -/
theorem singleton_homogeneous_gap :
    (∀ (n : ℕ) (p : Space 1 → ℂ), Homogeneous n p → ‖p (-1)‖ = ‖p 1‖) ∧
    (-1 : Space 1) ∉ hull {1} := by
  constructor
  · intro n p hp
    have e := hp.scale (-1) 1
    simp only [neg_smul, one_smul] at e
    rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  intro h
  have k := h _ ((Poly.entry (0 : Fin 1) 0).add (Poly.const (-1))) 0
    (by rintro Y rfl; simp)
  norm_num [Matrix.one_apply, ← sub_eq_add_neg] at k

end QuantumSpectral
