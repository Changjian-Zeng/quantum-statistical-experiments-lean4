import QuantumCommon.AtForwardMinimum
import QuantumCommon.AtForwardTagged

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2400000
variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem atForward_word_lower {A : Sq I} (h : A.PosSemidef) {n : ℕ}
    {P : Sq (Fin n → I)} {v m : ℝ} (hne : P ≠ 0)
    (he : P * tensorPowerMat A n = (v:ℂ) • P)
    (hv : 0 < v) (hm : 0 < m)
    (hmin : ∀ k, 0 < h.1.eigenvalues k → m ≤ h.1.eigenvalues k) :
    m^n ≤ v := by
  obtain ⟨x,hx⟩ := atForward_word h.1 hne he
  have ht (i : Fin n) : 0 < h.1.eigenvalues (x i) := by
    refine lt_of_le_of_ne (h.eigenvalues_nonneg _) (fun e => hv.ne ?_)
    rw [← hx, law, Finset.prod_eq_zero (Finset.mem_univ i) e.symm]
  rw [← hx, law]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (show (∏ _ : Fin n, m) ≤ ∏ i, h.1.eigenvalues (x i) from
      Finset.prod_le_prod₀ (fun _ _ => hm.le) (fun i _ => hmin _ (ht i)))

omit [DecidableEq I] in
theorem AtAngleTags.nonzero {D : Type} [Fintype D]
    {s : Fin 2 → Sq I} {P : Fin 2 → D → Sq I} {E : D → Sq I}
    {v : Fin 2 → D → ℝ} {c : D → ℝ} (h : AtAngleTags Z s P E v c)
    (i : Fin 2) (g : D) : P i g ≠ 0 := by
  fin_cases i
  · intro he
    have hh := (h.ha g).PE
    change P 0 g = 0 at he
    rw [he, Matrix.zero_mul] at hh
    exact (h.ha g).ne hh.symm
  · intro he
    change P 1 g = 0 at he
    have hh := (h.ha g).UU
    rw [atAngleU, he, Matrix.mul_zero, smul_zero, Matrix.zero_mul] at hh
    exact (h.ha g).ne hh.symm

/-- The lower bound is chosen once per base state, before either the block
    length or the family of angle tags is chosen. -/
theorem atForward_bound (hZ : ∀ i, IsQuantumState (Z i)) :
    ∃ m : Fin 2 → ℝ, (∀ i, 0 < m i ∧ m i ≤ 1) ∧
    ∀ {n : ℕ} {D : Type} [Fintype D] {s : Fin 2 → Sq (Fin n → I)}
      {P : Fin 2 → D → Sq (Fin n → I)} {E : D → Sq (Fin n → I)}
      {v : Fin 2 → D → ℝ} {c : D → ℝ},
      AtAngleTags (fcBlock Z n) s P E v c →
      ∀ i g, (m i)^n ≤ (E g).trace.re * v i g := by
  choose j hj hu hm using fun i => atForward_minimum (hZ i)
  refine ⟨fun i => (hZ i).1.1.eigenvalues (j i), fun i => ⟨hj i, hu i⟩, ?_⟩
  intro n D _ s P E v c h i g
  have hp := atForward_word_lower (hZ i).1 (n := n) (h.nonzero i g)
    (h.hv i g) (h.hpos i g) (hj i) (hm i)
  exact hp.trans (le_mul_of_one_le_left (h.hpos i g).le (h.ha g).trace_one_le)

theorem atForward_log (hZ : ∀ i, IsQuantumState (Z i)) :
    ∃ B : Fin 2 → ℝ, (∀ i, 0 ≤ B i) ∧
    ∀ {n : ℕ} {D : Type} [Fintype D] {s : Fin 2 → Sq (Fin n → I)}
      {P : Fin 2 → D → Sq (Fin n → I)} {E : D → Sq (Fin n → I)}
      {v : Fin 2 → D → ℝ} {c : D → ℝ},
      AtAngleTags (fcBlock Z n) s P E v c →
      ∀ i g, -Real.log ((E g).trace.re * v i g) ≤ (n:ℝ) * B i := by
  obtain ⟨m,hm,h⟩ := atForward_bound hZ
  refine ⟨fun i => -Real.log (m i),
    fun i => neg_nonneg.mpr (Real.log_nonpos (hm i).1.le (hm i).2), ?_⟩
  intro n D _ s P E v c ha i g
  have he := neg_le_neg (Real.log_le_log (pow_pos (hm i).1 n) (h ha i g))
  rw [Real.log_pow, ← mul_neg] at he
  exact he

end QuantumCommon
