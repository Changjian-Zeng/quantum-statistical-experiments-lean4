import QuantumCommon.GapPhase

/-! Extrapolation of finite exponential sums by eliminating one site. -/
noncomputable section
namespace QuantumCommon

variable {I : Type}

/-- The same phase may occur at several sites. -/
def sparseSum (S : Finset I) (ζ w : I → ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ S, w i * ζ i ^ r

private theorem sparse_shift (S : Finset I) (ζ w : I → ℂ) (r : ℕ) :
    sparseSum S ζ (fun i => w i * ζ i) r = sparseSum S ζ w (r+1) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem sparse_remove [DecidableEq I] (S : Finset I) (ζ w : I → ℂ)
    (r : ℕ) {b : I} (hb : b ∈ S) :
    sparseSum (S.erase b) ζ (fun i => w i * (ζ i - ζ b)) r =
      sparseSum S ζ w (r+1) - ζ b * sparseSum S ζ w r := by
  have he := Finset.add_sum_erase S (fun i => w i * (ζ i - ζ b) * ζ i ^ r) hb
  simp only [sub_self, mul_zero, zero_mul, zero_add] at he
  unfold sparseSum
  rw [he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem sparse_aux (S : Finset I) (ζ w : I → ℂ) (M n : ℕ) {σ : ℝ}
    (hz : ∀ i ∈ S, ‖ζ i‖ = 1) (hs : 0 ≤ σ)
    (hf : ∀ r : ℕ, M ≤ r → r < M + S.card → ‖sparseSum S ζ w r‖ ≤ σ)
    (hn : M + S.card ≤ n) :
    ‖sparseSum S ζ w 0‖ ≤ (4 : ℝ) ^ n * σ := by
  classical
  induction n generalizing S w M σ with
  | zero =>
    have he : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp he, sparseSum, Finset.sum_empty, norm_zero]
    positivity
  | succ n ih =>
    by_cases h : S.Nonempty
    · have hc : 0 < S.card := Finset.card_pos.mpr h
      obtain ⟨b, hb⟩ := h
      cases M with
      | zero =>
        exact (hf 0 le_rfl (by omega)).trans (le_mul_of_one_le_left hs
          (one_le_pow₀ (by norm_num)))
      | succ M =>
        have h1 : ‖sparseSum S ζ w 1‖ ≤ (4 : ℝ) ^ n * σ := by
          rw [← sparse_shift S ζ w 0]
          apply ih S _ M hz hs _ (by omega)
          intro r hr hr'
          rw [sparse_shift]
          exact hf _ (by omega) (by omega)
        have he := Finset.card_erase_of_mem hb
        have h2 : ‖sparseSum S ζ w 1 - ζ b * sparseSum S ζ w 0‖ ≤
            (4 : ℝ) ^ n * (2 * σ) := by
          rw [← sparse_remove S ζ w 0 hb]
          apply ih (S.erase b) _ (M+1) (fun i hi => hz i (Finset.mem_of_mem_erase hi))
            (by positivity) _ (by omega)
          intro r hr hr'
          rw [sparse_remove S ζ w r hb]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, hz b hb, one_mul, two_mul]
          exact add_le_add (hf _ (by omega) (by omega)) (hf _ hr (by omega))
        calc
          _ = ‖ζ b * sparseSum S ζ w 0‖ := by rw [norm_mul, hz b hb, one_mul]
          _ = ‖sparseSum S ζ w 1 - (sparseSum S ζ w 1 - ζ b * sparseSum S ζ w 0)‖ := by
            rw [sub_sub_cancel]
          _ ≤ _ := by
            refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
            rw [pow_succ]
            linarith [show 0 ≤ (4 : ℝ) ^ n * σ by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, sparseSum, Finset.sum_empty, norm_zero]
      positivity

/-- A block of consecutive samples controls the zeroth sample. This uses no
separation hypothesis on the phases and no interpolation denominators. -/
theorem gap_sparse (S : Finset I) (ζ w : I → ℂ) (M : ℕ) {σ : ℝ}
    (hz : ∀ i ∈ S, ‖ζ i‖ = 1) (hs : 0 ≤ σ)
    (hf : ∀ r : ℕ, M ≤ r → r < M + S.card → ‖sparseSum S ζ w r‖ ≤ σ) :
    ‖sparseSum S ζ w 0‖ ≤ (4 : ℝ) ^ (M + S.card) * σ :=
  sparse_aux S ζ w M _ hz hs hf le_rfl

/-- A bound on the absolute mass outside a set controls the discarded
part at every frequency. -/
theorem gap_sparse_full [Fintype I] [DecidableEq I]
    (S : Finset I) (ζ w : I → ℂ) (M : ℕ) {σ η : ℝ}
    (hz : ∀ i, ‖ζ i‖ = 1) (hs : 0 ≤ σ) (hη : ∑ i ∈ Sᶜ, ‖w i‖ ≤ η)
    (hf : ∀ r : ℕ, M ≤ r → r < M + S.card → ‖sparseSum Finset.univ ζ w r‖ ≤ σ) :
    ‖sparseSum Finset.univ ζ w 0‖ ≤ (4 : ℝ) ^ (M + S.card) * (σ + η) + η := by
  have he (r : ℕ) : sparseSum S ζ w r + sparseSum Sᶜ ζ w r =
      sparseSum Finset.univ ζ w r := Finset.sum_add_sum_compl S _
  have ht (r : ℕ) : ‖sparseSum Sᶜ ζ w r‖ ≤ η := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using hη
  have ha : 0 ≤ η := (norm_nonneg _).trans (ht 0)
  rw [← he]
  refine (norm_add_le _ _).trans (add_le_add
    (gap_sparse S ζ w M (fun i _ => hz i) (add_nonneg hs ha) ?_) (ht 0))
  intro r hr hr'
  have he' : sparseSum S ζ w r = sparseSum Finset.univ ζ w r - sparseSum Sᶜ ζ w r :=
    eq_sub_of_add_eq (he r)
  rw [he']
  exact (norm_sub_le _ _).trans (add_le_add (hf r hr hr') (ht r))

end QuantumCommon
