import QuantumSpectral.StrongEquatorGrid
import QuantumSpectral.StrongSample

/-! An arbitrary finite relative factor still requires at least n+1 points
when the threshold is allowed to vary at a fixed length. -/
namespace QuantumSpectral
open Set

variable {F : Set (Space 2)} {n d : ℕ}

theorem equator_approx_gap (sub : F ⊆ equator) (fin : F.Finite) (hn : 0 < n)
    (small : F.ncard ≤ n) {C : ℝ} (hc : 0 < C) :
    ∃ r : ℝ, C * bestSuccess {phaseState 0} equator n r <
      bestSuccess {phaseState 0} F n r := by
  obtain ⟨g,hg,pos,kill⟩ := equator_padded_test sub fin small
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let q := g (phaseState 0)
  let r := Real.log 2 + (Real.log C - Real.log q + 1) / n
  have feas : StrongFeasible {phaseState 0} F n r q := by
    refine ⟨g,hg,?_,fun Y hY => ?_⟩
    · rintro _ rfl
      exact le_rfl
    · rw [kill Y hY]
      exact (Real.exp_pos _).le
  refine ⟨r, lt_of_lt_of_le ?_ (feas.le_best phase_center_family)⟩
  rw [equator_best, ← Real.log_lt_log_iff (mul_pos hc (Real.exp_pos _)) pos,
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have le := mul_le_mul_of_nonpos_left (le_max_right (0:ℝ) (r - Real.log 2))
    (neg_nonpos.mpr hn'.le)
  unfold r at le ⊢
  rw [add_sub_cancel_left] at le ⊢
  conv_rhs at le => rw [neg_mul, mul_div_cancel₀ _ hn'.ne']
  change _ < Real.log q
  linarith

theorem equator_approx_min (sub : F ⊆ equator) (fin : F.Finite) (ne : F.Nonempty)
    {C : ℝ} (hc : 0 < C) (h : ∀ r : ℝ, bestSuccess {phaseState 0} F n r ≤
      C * bestSuccess {phaseState 0} equator n r) : n+1 ≤ F.ncard := by
  cases n with
  | zero =>
    let _ := fin.fintype
    have _ : Nonempty ↥F := ne.to_subtype
    rw [show F.ncard = Fintype.card ↥F from Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  | succ n =>
    by_contra! bad
    obtain ⟨r,hr⟩ := equator_approx_gap sub fin (Nat.succ_pos n) (Nat.le_of_lt_succ bad) hc
    exact hr.not_ge (h r)

theorem equator_sample_min (h : TestSample equator F n d) : n+1 ≤ F.ncard := by
  have ⟨sub,ne,fin,bd,_⟩ := h
  have hd : 0 < d := by
    let _ := fin.fintype
    have _ : Nonempty ↥F := ne.to_subtype
    apply lt_of_lt_of_le _ bd
    rw [show F.ncard = Fintype.card ↥F from Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact equator_approx_min sub fin ne (Nat.cast_pos.mpr hd)
    (h.best phase_center_family equator_family hd)

end QuantumSpectral
