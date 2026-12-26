import QuantumSpectral.RegWeight

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

variable {M Y : Space d} {h : ℝ}

theorem reg_weight_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : h ∈ Icc (0:ℝ) 1) :
    x^(1-h) * y^h ≤ max x y := by
  have k := hx.trans (le_max_left x y)
  refine (mul_le_mul (Real.rpow_le_rpow hx (le_max_left x y) (sub_nonneg.mpr hh.2))
    (Real.rpow_le_rpow hy (le_max_right x y) hh.1) (Real.rpow_nonneg hy _) (Real.rpow_nonneg k _)).trans ?_
  rw [← Real.rpow_add' k (show 1-h+h ≠ 0 by linarith),sub_add_cancel,Real.rpow_one]

theorem reg_weight_iff (px : X.PosSemidef) (py : Y.PosSemidef) (pm : M.PosSemidef) :
    M ∈ bareRegion {X,Y} ↔
      ∃ h ∈ Icc (0:ℝ) 1, ∀ n (f : Space d → ℝ), Trial d n f → f M ≤ f X ^ (1-h) * f Y ^ h := by
  refine ⟨reg_weight px py,?_⟩
  rintro ⟨z,hz,e⟩
  refine ⟨pm,?_⟩
  intro n f hf
  have m := (e n f hf).trans (reg_weight_max (hf.nonneg px) (hf.nonneg py) hz)
  rcases le_max_iff.mp m with u|v
  · exact ⟨⟨X,by simp⟩,u⟩
  exact ⟨⟨Y,by simp⟩,v⟩

end QuantumSpectral

#print axioms QuantumSpectral.reg_weight_max
#print axioms QuantumSpectral.reg_weight_iff
