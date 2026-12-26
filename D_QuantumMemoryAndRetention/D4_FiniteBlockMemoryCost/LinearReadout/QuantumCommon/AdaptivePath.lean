import QuantumCommon.Core

/-! A nondecreasing path below the initial and terminal norms of a complex path. -/
namespace QuantumCommon

private theorem path_minima (f : ℕ → ℝ) (a : ℝ) :
    ∃ L : ℕ → ℕ → ℝ, (∀ i j, L i j ≤ a) ∧
      (∀ i j r, i ≤ r → r ≤ j → L i j ≤ f r) ∧
      ∀ i j z, z ≤ a → (∀ r, i ≤ r → r ≤ j → z ≤ f r) → z ≤ L i j := by
  let B (i j : ℕ) := insert a ((Finset.Icc i j).image f)
  have ha (i j) : a ∈ B i j := Finset.mem_insert_self _ _
  have hb (i j) : (B i j).Nonempty := ⟨a, ha i j⟩
  refine ⟨fun i j => (B i j).min' (hb i j), fun i j => Finset.min'_le _ a (ha i j),
    fun i j r hi hj => ?_, fun i j z hz hf => ?_⟩
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨r,Finset.mem_Icc.mpr ⟨hi,hj⟩,rfl⟩))
  · have hm := (B i j).min'_mem (hb i j)
    rcases Finset.mem_insert.mp hm with h|h
    · exact hz.trans_eq h.symm
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
    obtain ⟨hi,hj⟩ := Finset.mem_Icc.mp hr
    exact (hf r hi hj).trans_eq he

theorem adaptive_path (C : ℕ → ℂ) {n k : ℕ} (hk : k ≤ n) (h0 : C 0 = 0) :
    ∃ S : ℕ → ℝ, S 0 = 0 ∧ S n = ‖C n‖ ∧
      (∀ i, i < n → S i ≤ S (i+1) ∧ S (i+1) - S i ≤ ‖C (i+1) - C i‖) ∧
      (∀ i, i ≤ k → S i ≤ ‖C i‖) ∧
      (∀ i, k ≤ i → i ≤ n → ‖C n‖ - S i ≤ ‖C n - C i‖) := by
  let a := min ‖C k‖ ‖C n‖
  let b := ‖C n‖ - a
  have ha : 0 ≤ a := le_min (norm_nonneg _) (norm_nonneg _)
  have hb : 0 ≤ b := sub_nonneg.mpr (min_le_right _ _)
  have hc : b ≤ ‖C n - C k‖ := by
    unfold b a
    rcases le_total ‖C k‖ ‖C n‖ with h|h
    · rw [min_eq_left h]
      exact norm_sub_norm_le _ _
    · rw [min_eq_right h, sub_self]
      exact norm_nonneg _
  obtain ⟨L,la,lf,lb⟩ := path_minima (fun r => ‖C r‖) a
  obtain ⟨R,ra,rf,rb⟩ := path_minima (fun r => ‖C n - C r‖) b
  have lk : L k k = a := by
    refine le_antisymm (la k k) (lb _ _ _ le_rfl ?_)
    intro r hr hr'
    rw [le_antisymm hr' hr]
    exact min_le_left _ _
  have rk : R k k = b := by
    refine le_antisymm (ra k k) (rb _ _ _ le_rfl ?_)
    intro r hr hr'
    rw [le_antisymm hr' hr]
    exact hc
  let S (i : ℕ) := if i ≤ k then L i k else ‖C n‖ - R k i
  have hl (i) (hi : i ≤ k) : S i = L i k := ite_eq_left hi
  have hr (i) (hi : k ≤ i) : S i = ‖C n‖ - R k i := by
    rcases hi.eq_or_lt with h|h
    · subst i
      rw [hl _ le_rfl, lk, rk]
      exact (sub_sub_cancel _ _).symm
    exact ite_eq_right h.not_ge
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl _ (Nat.zero_le _)]
    have h := lf 0 k 0 le_rfl (Nat.zero_le _)
    rw [h0, norm_zero] at h
    exact le_antisymm h (lb _ _ _ ha fun _ _ _ => norm_nonneg _)
  · rw [hr _ hk]
    have h := rf k n n hk le_rfl
    rw [sub_self, norm_zero] at h
    rw [le_antisymm h (rb _ _ _ hb fun _ _ _ => norm_nonneg _), sub_zero]
  · intro i _
    have hd := norm_nonneg (C (i+1) - C i)
    rcases lt_or_ge i k with hi|hi
    · rw [hl _ hi.le, hl _ hi]
      refine ⟨lb _ _ _ (la i k) (fun r h h' => lf _ _ _ (by omega) h'), ?_⟩
      apply sub_le_comm.mp
      refine lb _ _ _ (le_trans (sub_le_self _ hd) (la _ _)) ?_
      intro r h h'
      rcases h.eq_or_lt with e|e
      · subst r
        linarith only [lf (i+1) k (i+1) le_rfl hi, norm_sub_norm_le (C (i+1)) (C i)]
      exact (sub_le_self _ hd).trans (lf _ _ _ e h')
    · rw [hr _ hi, hr _ (by omega)]
      have hmono : R k (i+1) ≤ R k i :=
        rb _ _ _ (ra _ _) (fun r h h' => rf _ _ _ h (by omega))
      have hdiff : R k i - ‖C (i+1) - C i‖ ≤ R k (i+1) := by
        refine rb _ _ _ (le_trans (sub_le_self _ hd) (ra _ _)) ?_
        intro r h h'
        rcases le_or_gt r i with e|e
        · exact (sub_le_self _ hd).trans (rf _ _ _ h e)
        have hri : r = i+1 := by omega
        have ht := norm_sub_norm_le (C n - C i) (C n - C (i+1))
        rw [sub_sub_sub_cancel_left] at ht
        rw [hri]
        linarith only [rf k i i hi le_rfl, ht]
      constructor <;> linarith only [hmono, hdiff]
  · intro i hi
    rw [hl _ hi]
    exact lf _ _ _ le_rfl hi
  · intro i hi _
    rw [hr _ hi, sub_sub_cancel]
    exact rf _ _ _ hi le_rfl

end QuantumCommon
