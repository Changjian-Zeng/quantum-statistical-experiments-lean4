import QuantumCommon.GapGrid

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {q M N p U : ℕ} {μ τ : ℝ}
    {w : J → I → ℝ} {x : I → ℝ}

def gapModes (d : ℕ) : Finset ℤ := Finset.Icc (-(d:ℤ)) (d:ℤ)

def aliasCoeff (q : ℕ) (l : ℤ) : ℂ :=
  ∑ a : Fin q, gapPhase ((l:ℝ) * gridArg q a)

theorem alias_zero (q : ℕ) : aliasCoeff q 0 = (q:ℂ) := by
  simp [aliasCoeff,gapPhase]

theorem alias_vanish {l : ℤ} (hn : l ≠ 0) (hl : |l| < (q:ℤ)) : aliasCoeff q l = 0 := by
  unfold aliasCoeff
  rw [Fin.sum_univ_eq_sum_range (fun b => gapPhase ((l:ℝ)*gridArg q b))]
  exact grid_orthogonal hn hl

theorem alias_size (q : ℕ) (l : ℤ) : ‖aliasCoeff q l‖ ≤ (q:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [phase_norm]

def aliasTail (d M : ℕ) (τ : ℝ) (w : J → I → ℝ) (x : I → ℝ) (j : J) : ℝ :=
  ∑ l ∈ (gapModes d).filter (fun l => (M:ℤ) ≤ |l|), ‖probeChar w x (-(l:ℝ)*τ) j‖

omit [Fintype J] in
theorem alias_estimate (d : ℕ) {c : ℤ → ℂ}
    (hq : q = 4*M) (hm : 0 < M) (hc : ∀ l, ‖c l‖ ≤ μ) (hμ : 0 ≤ μ)
    (τ : ℝ) (w : J → I → ℝ) (x : I → ℝ) (j : J)
    {r : ℕ} (hr : r = 0 ∨ M ≤ r ∧ r < 3*M) (a : ℝ) :
    ‖∑ l ∈ (gapModes d).erase 0, c l * gapPhase ((l:ℝ)*a) *
      probeChar w x (-(l:ℝ)*τ) j * aliasCoeff q (l + r)‖ ≤
    (q:ℝ)*μ*aliasTail d M τ w x j := by
  let S := (gapModes d).filter fun l => (M:ℤ) ≤ |l|
  have hs : S ⊆ (gapModes d).erase 0 := by
    intro l hl
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_erase.mpr ⟨by intro h0; rw [h0,abs_zero] at h'; omega,h⟩
  rw [← Finset.sum_subset hs (by
    intro l hl hn
    obtain ⟨hl',hl''⟩ := Finset.mem_erase.mp hl
    have hsm : |l| < (M:ℤ) := lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hl'',h⟩)
    rw [abs_lt] at hsm
    rw [alias_vanish (by omega : l + (r:ℤ) ≠ 0) (by rw [abs_lt]; omega : |l + (r:ℤ)| < (q:ℤ)),mul_zero])]
  refine (norm_sum_le _ _).trans ?_
  unfold aliasTail
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul,norm_mul,norm_mul,phase_norm,mul_one]
  calc
    _ ≤ μ * ‖probeChar w x (-(l:ℝ)*τ) j‖ * (q:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hc l) (norm_nonneg _)) (alias_size _ _)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end QuantumCommon
