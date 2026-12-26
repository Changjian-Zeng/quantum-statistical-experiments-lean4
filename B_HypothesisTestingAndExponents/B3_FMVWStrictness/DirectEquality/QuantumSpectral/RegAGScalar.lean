import QuantumSpectral.RegWeightIff

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

theorem reg_ag_scalar {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : h ∈ Icc (0:ℝ) 1)
    (k : ∀ q : ℝ, 0 < q → q^h * z ≤ (1-h)*x + h*(q*y)) : z ≤ x^(1-h) * y^h := by
  have pos (ε : ℝ) (p : 0 < ε) : z ≤ (x+ε)^(1-h) * (y+ε)^h := by
    have a : 0 < x + ε := by positivity
    have b : 0 < y + ε := by positivity
    let q := (x+ε)/(y+ε)
    have u : 0 < q := div_pos a b
    have v : q * (y+ε) = x+ε := div_mul_cancel₀ _ b.ne'
    have l : q^h * z ≤ x+ε := by
      refine (k q u).trans ?_
      have p1 := mul_le_mul_of_nonneg_left (show x ≤ x+ε by linarith) (sub_nonneg.mpr hh.2)
      have p2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (show y ≤ y+ε by linarith) u.le) hh.1
      rw [v] at p2
      linarith
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos u h)
    refine l.trans_eq ?_
    rw [mul_left_comm,← Real.mul_rpow u.le b.le,v,
      ← Real.rpow_add a,sub_add_cancel,Real.rpow_one]
  let ε := fun i : ℕ => (1:ℝ)/(i+1)
  have p : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have u := ((tendsto_const_nhds (x := x)).add p).rpow_const (Or.inr (sub_nonneg.mpr hh.2))
  have v := ((tendsto_const_nhds (x := y)).add p).rpow_const (Or.inr hh.1)
  simpa only [add_zero] using le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := z))
    (u.mul v) (fun i => pos _ (by unfold ε; positivity))

end QuantumSpectral

#print axioms QuantumSpectral.reg_ag_scalar
