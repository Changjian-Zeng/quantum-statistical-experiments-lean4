import LpiSheetBound
import LpiBridgeRare

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial
variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (V : T → Submodule ℂ (D → ℂ))

local notation "Pol" => MvPolynomial (D × D) ℂ

omit [Fintype T] [DecidableEq T] in
theorem sheet_block {b l : ℕ} {M : ℝ} {g : ℕ → Pol}
    (hg : Jet (1-Ortho (⨅ i, V i)) b M g)
    (hm : ∀ i : T, ∃ f : ℕ → Pol, (∀ n, Sand (Ortho (V i)) 1 (f n) = f n) ∧
      MatchJet (Ortho (V i)) 1 (l+1) f g) :
    let H := Ortho (⨅ i, V i)
    let Q := 1-H
    ∃ B : ∀ n, Sq (Fin n → D),
      B 0 = 1 ∧ (∀ n, SlotSymm (B n)) ∧ (∀ n, b < n → B n = 0) ∧
      (∀ n, ‖B n‖ ≤ M) ∧ (∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n) ∧
      ∀ u : ℕ, ∀ i : T, let P := Ortho (V i)
        Tens u P * localSum B u * RareProj P u l = localSum B u * RareProj P u l ∧
        LinearMap.range (localSum B u * RareProj P u l).mulVecLin ≤ PowSpace u (V i) ∧
        (rareSpace P u l).map (localSum B u).mulVecLin ≤ PowSpace u (V i) := by
  obtain ⟨hg0,hgh,hgs,hgz,hgm⟩ := hg
  have hq := (sheet_perp _ (ortho_spec (⨅ i, V i)).2.1 (ortho_spec _).1).1
  obtain ⟨B,hb,hs,he,ht,hn⟩ := bridge_lift_mass hq g hgh hg0 hgs
  refine ⟨B,hb,hs,?_,fun n => (hn n).trans (hgm n),ht,?_⟩
  · intro n h
    apply norm_le_zero_iff.mp
    apply (hn n).trans
    rw [hgz n h]
    simp
  intro u i
  obtain ⟨f,hf,hf'⟩ := hm i
  apply sheet_support
  exact bridge_rare (ortho_spec _).2.1 f hf B hs
    (fun n => by rw [he]; exact hf' n) u

end LocalPolynomialInterpolation
