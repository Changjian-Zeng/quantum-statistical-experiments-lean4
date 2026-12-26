import QuantumSpectral.StrongBase
import QuantumSpectral.StrongSquare
import QuantumSpectral.SphereBound
import QuantumSpectral.StrongSym
import QuantumSpectral.TestOrder

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem sphere_square_pair {d : ℕ} (B C : Space d) :
    sq (B*C) = expectation (C*Cᴴ) (Bᴴ*B) := by
  rw [sq, expectation, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Cᴴ Bᴴ B, Matrix.trace_mul_cycle]

/-- A bound on tensor powers controls every symmetric positive pairing. -/
theorem sphere_pair {m n : ℕ} (hne : ∃ X : Space m, sq X = 1) (hn : 0 < n) {A D : Space (m^n)}
    (ha : A.PosSemidef) (sa : A ∈ symSubalg m n)
    (hd : D.PosSemidef) (sd : D ∈ symSubalg m n)
    (h : ∀ Z : Space m, sq Z ≤ 1 → expectation (matTensorPow (Z*Zᴴ) n) A ≤ 1) :
    expectation D A ≤ (Nat.multichoose (m^2) n : ℝ) * D.trace.re := by
  obtain ⟨B,hB,eB,eB'⟩ := sym_factor ha sa
  obtain ⟨C,hC,eC,eC'⟩ := sym_factor hd sd
  have tr : sq C = D.trace.re := by rw [sq, eC]
  have hx := (isUnitalStarSubalg_symSubalg m n).mul_mem hB hC
  have bound (Z : Space m) (hz : sq Z ≤ 1) :
      ‖evalWord n (B*C) Z‖ ≤ Real.sqrt D.trace.re := by
    have u : sq (Bᴴ * matTensorPow Z n) ≤ 1 := by
      rw [sphere_square_pair, conjTranspose_conjTranspose, eB', word_adj, ← word_mul]
      exact h Z hz
    rw [evalWord, conjTranspose_mul, Matrix.mul_assoc, ← tr]
    exact (sq_cauchy C _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (by simpa using Real.sqrt_le_sqrt u))
  have p := sphere_bound hne hn (B*C) hx bound
  rw [sphere_square_pair, eC', eB, Real.sq_sqrt (Complex.nonneg_iff.mp hd.trace_nonneg).1] at p
  exact p

/-- Permutation averaging extends the bound to arbitrary positive probes. -/
theorem sphere_effect {m n : ℕ} (hne : ∃ X : Space m, sq X = 1) (hn : 0 < n)
    (hd : 1 ≤ (Nat.multichoose (m^2) n : ℝ)) {A : Space (m^n)}
    (ha : A.PosSemidef) (sa : A ∈ symSubalg m n)
    (h : ∀ Z : Space m, sq Z ≤ 1 → expectation (matTensorPow (Z*Zᴴ) n) A ≤ 1) :
    Eff (((Nat.multichoose (m^2) n : ℝ))⁻¹ • A) := by
  have pos : 0 < (Nat.multichoose (m^2) n : ℝ) := zero_lt_one.trans_le hd
  have hs := ha.smul (inv_pos.mpr pos).le
  refine ⟨hs, Matrix.le_iff.mp ((test_order hs PosSemidef.one).mpr ?_)⟩
  intro X hX
  obtain ⟨D,hd,sd,tr,law⟩ := sym_positive (m := m) (n := n) hX
  have b := sphere_pair hne hn ha sa hd sd h
  rw [expectation, law A sa, tr] at b
  unfold expectation
  rw [Matrix.one_mul, Matrix.smul_mul, trace_smul,
    Complex.smul_re, smul_eq_mul, Matrix.trace_mul_comm A X]
  exact (inv_mul_le_iff₀ pos).mpr b

theorem sphere_cap {m n : ℕ} (hne : ∃ X : Space m, sq X = 1) (hn : 0 < n)
    (hd : 1 ≤ (Nat.multichoose (m^2) n : ℝ)) {f : Space m → ℝ} (hf : Trial m n f)
    (h : ∀ Z : Space m, sq Z ≤ 1 → f (Z*Zᴴ) ≤ 1) :
    ∃ g, Readout m n g ∧ ∀ X : Space m, X.PosSemidef → (Nat.multichoose (m^2) n : ℝ) * g X = f X := by
  obtain ⟨A,ha,e⟩ := hf
  obtain ⟨B,hb,sb,_,pair⟩ := sym_positive (m := m) (n := n) ha
  have eq (X : Space m) (hx : X.PosSemidef) :
      expectation (matTensorPow X n) B = f X := by
    rw [e X hx]
    unfold expectation
    rw [Matrix.trace_mul_comm, pair _ (matTensorPow_mem_symSubalg X n), Matrix.trace_mul_comm]
  have upper (Z : Space m) (hz : sq Z ≤ 1) :
      expectation (matTensorPow (Z*Zᴴ) n) B ≤ 1 := by
    rw [eq _ (posSemidef_self_mul_conjTranspose Z)]
    exact h Z hz
  have eff := sphere_effect hne hn hd hb sb upper
  have pos : 0 < (Nat.multichoose (m^2) n : ℝ) := zero_lt_one.trans_le hd
  refine ⟨fun X => expectation (matTensorPow X n) (((Nat.multichoose (m^2) n : ℝ))⁻¹ • B),
    ⟨_,eff,fun _ _ => rfl⟩,fun X hx => ?_⟩
  simp only [← eq X hx, expectation, Matrix.mul_smul, trace_smul, Complex.smul_re,
    smul_eq_mul, mul_inv_cancel_left₀ pos.ne']

end QuantumSpectral
