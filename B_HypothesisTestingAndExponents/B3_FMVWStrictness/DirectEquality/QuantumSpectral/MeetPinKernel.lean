import QuantumSpectral.MeetPairIntertwine
import QuantumSpectral.SplitTestJensen
import QuantumSpectral.SingleDom

/-! An average of the identity and a unitary conjugation decreases every
positive trace power of order at least one. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D B M U V : Space d} {p : ℝ}

def meetPin (D M : Space d) : Space d := (1/2 : ℝ) • (M + D * M * Dᴴ)

theorem meetPin_psd (D : Space d) (pm : M.PosSemidef) : (meetPin D M).PosSemidef :=
  (pm.add (pm.mul_mul_conjTranspose_same D)).smul (by norm_num : (0:ℝ) ≤ 1/2)

private def pinKernel (D U V : Space d) (i j : Fin d) : ℝ :=
  (1/2) * (splitKernel 1 U V i j + splitKernel D U V i j)

private theorem pin_row (hd : D*Dᴴ=1) (hu : U*Uᴴ=1) (hv : V*Vᴴ=1) (i : Fin d) :
    ∑ j, pinKernel D U V i j ≤ 1 := by
  unfold pinKernel
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [split_kernel_row hd.le hu hv i,
    split_kernel_row (D := 1) (by simp) hu hv i]

private theorem pin_col (hd : D*Dᴴ=1) (hu : U*Uᴴ=1) (hv : V*Vᴴ=1) (j : Fin d) :
    ∑ i, pinKernel D U V i j ≤ 1 := by
  unfold pinKernel
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [split_kernel_col (mul_eq_one_comm.mp hd).le hu hv j,
    split_kernel_col (D := 1) (by simp) hu hv j]

private theorem pin_mix (D U V : Space d) (x : Fin d → ℝ) (i : Fin d) :
    expectation (meetPin D (V * diagonal (fun j => (x j : ℂ)) * Vᴴ)) (basisTest U i) =
      ∑ j, pinKernel D U V i j * x j := by
  have id := split_kernel_mix 1 U V x i
  rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one] at id
  simp only [pinKernel,mul_assoc,add_mul,← Finset.mul_sum,Finset.sum_add_distrib,
    ← split_kernel_mix,← id]
  simp only [meetPin,expectation,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,
    Complex.smul_re,smul_eq_mul,Complex.add_re,Matrix.mul_assoc]

theorem meetPin_moment (hd : D*Dᴴ=1) (pm : M.PosSemidef) (hp : 1 ≤ p) :
    (matPosRpow (meetPin D M) p).trace.re ≤ (matPosRpow M p).trace.re := by
  let h := pm.isHermitian
  let V : Space d := h.eigenvectorUnitary
  let x := h.eigenvalues
  have hv : V * Vᴴ = 1 := unitary_mul_conjTranspose h.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := unitary_conjTranspose_mul h.eigenvectorUnitary
  have diag : M = V * diagonal (fun j => (x j : ℂ)) * Vᴴ := isHermitian_spectral_eq h
  have xp : ∀ j, 0 ≤ x j := pm.eigenvalues_nonneg
  have eval : (matPosRpow M p).trace.re = ∑ j, x j ^ p := by
    rw [matPosRpow_eq_of_unitary_diag h hv' hv x diag,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc,hv',Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases (xp j).eq_or_lt with z|z
    · rw [← z,Real.zero_rpow (zero_lt_one.trans_le hp).ne']
      simp
    · simp [z]
  obtain ⟨U,hu,eq⟩ := moment_basis (meetPin_psd D pm) (zero_lt_one.trans_le hp)
  rw [← eq,eval]
  simp only [← basis_read,diag,pin_mix]
  apply split_substochastic hp x xp (pinKernel D U V) _ (pin_row hd hu hv) (pin_col hd hu hv)
  exact fun i j => mul_nonneg (by norm_num) (add_nonneg (split_kernel_pos _ _ _ _ _)
    (split_kernel_pos _ _ _ _ _))

end QuantumSpectral

#print axioms QuantumSpectral.meetPin
#print axioms QuantumSpectral.meetPin_psd
#print axioms QuantumSpectral.meetPin_moment
