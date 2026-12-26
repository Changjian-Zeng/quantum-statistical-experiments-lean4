import QuantumCommon.ActiveWord

/-! Explicit length control for connecting active labels inside a minimal
auxiliary summand. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder

variable {σ : Type} {a n : ℕ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E : Matrix (Fin a) (Fin a) ℂ} {u : Fin a → ℂ}

private def activeSpace (D : σ → Matrix (Fin a) (Fin a) ℂ) (u : Fin a → ℂ) (n : ℕ) :=
  Submodule.span ℂ {v | ∃ l : List σ, l.length ≤ n ∧ tapWord D l u = v}

private theorem active_mono (D : σ → Matrix (Fin a) (Fin a) ℂ) (u : Fin a → ℂ) (n : ℕ) :
    activeSpace D u n ≤ activeSpace D u (n+1) := by
  apply Submodule.span_mono
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, Nat.le_succ_of_le hl, rfl⟩

private theorem active_step (i : σ) (v : Fin a → ℂ) (hv : v ∈ activeSpace D u n) :
    D i *ᵥ v ∈ activeSpace D u (n+1) := by
  unfold activeSpace at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact Submodule.subset_span ⟨i :: l, by simpa using hl, rfl⟩
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [mulVec_add]; exact Submodule.add_mem _ h g
  | smul c x _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ c h

private theorem active_saturates (hd : ∀ i, (D i).IsHermitian)
    (he : IsMinProjIn (rowComm D) E) (hu : u ≠ 0) (heu : E *ᵥ u = u) :
    ∃ n, n < E.rank ∧ activeSpace D u n = LinearMap.range E.mulVecLin := by
  have hle (m) : activeSpace D u m ≤ LinearMap.range E.mulVecLin := by
    rw [tap_range_eq hd he hu heu]
    apply Submodule.span_mono
    rintro _ ⟨l, _, rfl⟩
    exact ⟨l, rfl⟩
  have hm (m) : u ∈ activeSpace D u m :=
    Submodule.subset_span ⟨[], Nat.zero_le _, rfl⟩
  by_contra! hn
  have hg (m) (hl : m < E.rank) : activeSpace D u m < activeSpace D u (m+1) := by
    refine lt_of_le_of_ne (active_mono D u m) ?_
    intro h
    apply hn m hl
    refine le_antisymm (hle m) ?_
    rw [tap_range_eq hd he hu heu]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact hm m
    | cons i l ih =>
      rw [h]
      exact active_step i _ ih
  have hdim (m) (hl : m ≤ E.rank) : m + 1 ≤ Module.finrank ℂ (activeSpace D u m) := by
    induction m with
    | zero =>
      by_contra! hz
      have hh := hm 0
      rw [Submodule.finrank_eq_zero.mp (by omega : Module.finrank ℂ (activeSpace D u 0) = 0)] at hh
      exact hu hh
    | succ m ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (hg m hl)))
  exact (Nat.not_succ_le_self E.rank)
    ((hdim E.rank le_rfl).trans (Submodule.finrank_mono (hle E.rank)))

private theorem active_connect_bounded (hd : ∀ i, (D i).IsHermitian)
    (he : IsMinProjIn (rowComm D) E) (hu : u ≠ 0)
    (heu : E *ᵥ u = u) {i : σ} (hi : D i * E ≠ 0) :
    ∃ l : List σ, l.length < E.rank ∧ D i *ᵥ tapWord D l u ≠ 0 := by
  obtain ⟨m, hm, hs⟩ := active_saturates hd he hu heu
  by_contra! hz
  have hle : LinearMap.range E.mulVecLin ≤ LinearMap.ker (D i).mulVecLin := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    exact hz l (hl.trans_lt hm)
  apply hi
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, zero_mulVec]
  exact hle ⟨_, rfl⟩

private theorem active_bound_preserved (he : E ∈ rowComm D) (l : List σ) :
    E * (l.map D).prod = (l.map D).prod * E := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact Commute.mul_right (he i) ih

/-- The chosen word stays nonzero on the specified summand. Its connecting
subwords may use any labels, including labels outside the finite set. -/
theorem active_word_finset_bound (hd : ∀ i, (D i).IsHermitian)
    (he : IsMinProjIn (rowComm D) E) (s : Finset σ) :
    ∃ l : List σ, l.length ≤ E.rank * s.card ∧ (l.map D).prod * E ≠ 0 ∧ ∀ i ∈ s, D i * E ≠ 0 → i ∈ l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simpa using he.2.1, by simp⟩
  | @insert i s hnew ih =>
    obtain ⟨l, hdlen, hl, hw⟩ := ih
    rw [Finset.card_insert_of_notMem hnew, Nat.mul_succ]
    by_cases hi : D i * E = 0
    · refine ⟨l, by omega, hl, fun j hj hn => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact (hn hi).elim
      · exact hw j hs hn
    obtain ⟨x, hx⟩ : ∃ x, ((l.map D).prod * E) *ᵥ x ≠ 0 := by
      by_contra! hz
      exact hl (Matrix.ext_of_mulVec_single fun j => by rw [hz, zero_mulVec])
    have hfix : E *ᵥ (((l.map D).prod * E) *ᵥ x) = ((l.map D).prod * E) *ᵥ x := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, active_bound_preserved he.1.1,
        Matrix.mul_assoc, he.1.2.2]
    obtain ⟨w, hwlen, h⟩ := active_connect_bounded hd he hx hfix hi
    refine ⟨i :: (w ++ l), ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_append]
      omega
    · intro hz
      apply h
      rw [tapWord_prod, mulVec_mulVec, mulVec_mulVec]
      simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append,
        Matrix.mul_assoc] at hz
      rw [Matrix.mul_assoc, hz, zero_mulVec]
    · intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (hw j hs hn)))

end QuantumCommon
