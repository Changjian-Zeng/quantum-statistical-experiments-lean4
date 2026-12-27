import LpiGrid

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
omit [Fintype D] [DecidableEq D] in
theorem move_zero (g : ℕ → Pol) (n : ℕ) : SeriesMove 0 g n = g n := by
  dsimp only
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hn
    have h : n-i ≠ 0 := by rw [mem_range] at hi; omega
    rw [zero_pow h,zero_mul,smul_zero]
  · simp

omit [Fintype D] [DecidableEq D] in
theorem move_initial (t : Pol) (g : ℕ → Pol) : SeriesMove t g 0 = g 0 := by simp

theorem match_self (P : Sq D) (l : ℕ) (g : ℕ → Pol) : MatchJet P P l g g := by
  intro n
  rw [sub_self,letter_zero,move_zero,sub_self]
  exact Ideal.zero_mem _

theorem move_transfer {R P U : Sq D} (l : ℕ) (g f : ℕ → Pol)
    (h : MatchJet R P l f g) (n : ℕ) :
    SeriesMove (Letter (P-U)) g n - SeriesMove (Letter (R-U)) f n ∈ (DefectIdeal R)^l := by
  have he := move_congr ((DefectIdeal R)^l) (Letter (P-U)) g (SeriesMove (Letter (R-P)) f) n h
  rwa [move_move,← letter_add,sub_add_sub_cancel] at he

theorem move_pair {R P V : Sq D}
    (he : DefectIdeal R ≤ DefectIdeal P ⊔ DefectIdeal V) (U : Sq D) (l : ℕ)
    (f g h : ℕ → Pol) (ha : MatchJet R P l f g) (hb : MatchJet R V l f h) (n : ℕ) :
    SeriesMove (Letter (P-U)) g n - SeriesMove (Letter (V-U)) h n ∈
      (DefectIdeal P ⊔ DefectIdeal V)^l := by
  have hm := Ideal.sub_mem ((DefectIdeal R)^l) (move_transfer (U := U) l g f ha n)
    (move_transfer (U := U) l h f hb n)
  rw [sub_sub_sub_cancel_right] at hm
  exact (pow_le_pow_left' he l) hm


end LocalPolynomialInterpolation
