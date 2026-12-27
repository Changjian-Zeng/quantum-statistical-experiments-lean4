import LpiSheetMain

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D] [Finite T]

theorem local_interpolation (V : T → Submodule ℂ (D → ℂ)) :
    let H := Ortho (⨅ i, V i)
    let Q := 1-H
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : ℕ,
    ∃ (b : ℕ) (B A : ∀ n, Sq (Fin n → D)),
      ((2*b:ℕ):ℝ) ≤ C * (l+1) ∧ B 0 = 1 ∧
      (∀ n, b < n → B n = 0) ∧ (∀ n, 2*b < n → A n = 0) ∧
      (∀ n, SlotSymm (B n) ∧ Tens n Q * B n = B n ∧ B n * Tens n Q = B n ∧
        ‖B n‖ ≤ Real.exp (C*(l+1))) ∧
      (∀ n, SlotSymm (A n) ∧ (A n)ᴴ = A n ∧ Tens n Q * A n = A n ∧ A n * Tens n Q = A n ∧
        ‖A n‖ ≤ Real.exp (C*(l+1))) ∧
      ∀ u : ℕ, let L := localSum B u
        SlotSymm L ∧ L ∈ degreeSpace D u b ∧ L * Tens u H = Tens u H ∧
        (∀ s : Finset (Fin u), slotEmbed s (resetPow Q) * L = L * slotEmbed s (resetPow Q)) ∧
        (∀ s : Finset (Fin u), SlotTensor (fun j => if j ∈ s then Q else H) * L =
          L * SlotTensor (fun j => if j ∈ s then Q else H)) ∧
        (∀ i : T, let P := Ortho (V i)
          Tens u P * L * RareProj P u l = L * RareProj P u l ∧
          LinearMap.range (L * RareProj P u l).mulVecLin ≤ PowSpace u (V i) ∧
          (rareSpace P u l).map L.mulVecLin ≤ PowSpace u (V i)) ∧
        Lᴴ * L - 1 ∈ degreeSpace D u (2*b) ∧
        Lᴴ * L - 1 = ∑ s : Finset (Fin u) with 0 < s.card ∧ s.card ≤ 2*b, localTerm A s := by
  classical
  let _ := Fintype.ofFinite T
  exact sheet_interpolation V

end LocalPolynomialInterpolation
