import LpiSheetBlock
import LpiSheetSeries

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial
variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (V : T → Submodule ℂ (D → ℂ))

local notation "Pol" => MvPolynomial (D × D) ℂ

theorem sheet_interpolation :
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
  obtain ⟨c,_,C,hC,hg⟩ := sheet_series_aux V _ (sheet_grid V)
    (congrArg (fun S => Ortho S) (sheet_empty V))
    (fun i => congrArg (fun S => Ortho S) (sheet_row V i))
  let a : ℝ := C + c
  have ha : 1 ≤ a := hC.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨10*a,by linarith only [ha],?_⟩
  intro l
  obtain ⟨g,ht,hm⟩ := hg (l+1) (Nat.succ_pos _)
  obtain ⟨B,hi,hs,hz,hn,hd,hw⟩ := sheet_block V (l := l) ht hm
  obtain ⟨hg',he⟩ := sheet_exponent c C hC l
  obtain ⟨hq,hq',hh,hh'⟩ := sheet_perp _ (ortho_spec (⨅ i, V i)).2.1 (ortho_spec _).1
  obtain ⟨A,hb,hA,hz',h⟩ := effect_expansion hg' hs hi hz (fun n => (hn n).trans he) hq hq' hd
  refine ⟨c*(l+1),B,A,hb,hi,hz,hz',?_,hA,?_⟩
  · intro n
    refine ⟨hs n,(hd n).1,(hd n).2,(hn n).trans (he.trans ?_)⟩
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change a ≤ 10*a
    linarith only [ha]
  intro u
  exact ⟨eff_local_symm hs u,(h u).1,eff_local_fix hh hd hi u,
    fun s => eff_sum_comm hq hd s,fun s => eff_local_mode hh hh' hq hd s,hw u,(h u).2⟩

end LocalPolynomialInterpolation
