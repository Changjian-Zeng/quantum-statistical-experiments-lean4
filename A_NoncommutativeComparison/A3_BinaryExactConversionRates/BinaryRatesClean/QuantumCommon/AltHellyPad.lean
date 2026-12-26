import QuantumCommon.AltHellySep

noncomputable section
namespace QuantumCommon

variable {J E : Type} [Nonempty J] {f : J → E → ℝ} {K : Set E}

/-- Pad a finite distribution with zero weights, keeping every expectation. -/
theorem pad_distribution {T : Finset J} {w : J → ℝ} {n : ℕ} (ht : T.card ≤ n)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j ∈ T, w j = 1) :
    ∃ (q : Fin n → J) (v : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
      ∀ h : J → ℝ, (∑ i, v i * h (q i)) = ∑ j ∈ T, w j * h j := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin n) by simpa using ht)
  let q := Function.extend e (fun j : T => j.val) (fun _ => j₀)
  let v := Function.extend e (fun j : T => w j) (fun _ => 0)
  have hv (j : T) : v (e j) = w j := e.injective.extend_apply _ _ _
  have hz (i : Fin n) (hi : i ∉ Set.range e) : v i = 0 := Function.extend_apply' _ _ _ hi
  refine ⟨q, v, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [hv]
      exact hw _
    rw [hz _ hi]
  · rw [← Fintype.sum_of_injective e e.injective (fun j : T => w j) v hz
      (fun j => (hv j).symm), Finset.sum_coe_sort]
    exact hs
  · intro h
    rw [← Finset.sum_coe_sort T (fun j => w j * h j)]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      rw [hz _ hi, zero_mul]
    · intro j
      rw [hv, show q (e j) = j.val from e.injective.extend_apply _ _ _]

/-- Strict separation gives positive total mass when the domain is nonempty. -/
theorem distribution_of_strict_bound {T : Finset J} {w : J → ℝ} {n : ℕ} {r ε : ℝ}
    (hne : K.Nonempty) (ht : T.card ≤ n) (hw : ∀ j, 0 ≤ w j) (hε : 0 < ε)
    (h : ∀ x ∈ K, (∑ j ∈ T, w j * (f j x - r)) ≤ -ε) :
    ∃ (q : Fin n → J) (v : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
      ∀ x ∈ K, (∑ i, v i * f (q i) x) < r := by
  let m := ∑ j ∈ T, w j
  have hm : 0 < m := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hw j) ?_
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp he.symm
    obtain ⟨x,hx⟩ := hne
    have hh := h x hx
    rw [Finset.sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul])] at hh
    exact (neg_neg_of_pos hε).not_ge hh
  obtain ⟨q,v,hv,hv',he⟩ := pad_distribution ht
    (w := fun j => w j / m) (fun j => div_nonneg (hw j) hm.le)
    (by rw [← Finset.sum_div]; exact div_self hm.ne')
  refine ⟨q,v,hv,hv',fun x hx => ?_⟩
  rw [he (fun j => f j x)]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  apply (div_lt_iff₀ hm).mpr
  have hh := (h x hx).trans_lt (neg_neg_of_pos hε)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
  rw [mul_comm r]
  exact sub_neg.mp hh

end QuantumCommon
