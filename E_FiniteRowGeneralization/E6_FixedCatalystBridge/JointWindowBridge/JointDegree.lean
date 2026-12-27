import JointAnchors
import FrequencyMerge
import ZeroOrders

noncomputable section
namespace JointDegree

variable {I J : Type} [Fintype I] [Fintype J] {r : ℝ}
    {w a : I → ℝ} {v b : J → ℝ}

theorem log_not_affine (hw : ∀ i, 0 < w i) (ha : ∃ i j, a i ≠ a j) :
    ¬ ∃ c d : ℝ, ∀ t : ℝ, Real.log (∑ i, w i * Real.exp (a i * t)) = c * t + d := by
  obtain ⟨m, _, hm, u, z, hu, hz, he⟩ := indexSum_merge w a hw ha
  have : Nonempty I := ⟨ha.choose⟩
  rintro ⟨c, d, eq⟩
  apply realPartSum_not_exp_affine hm hz hu
  refine ⟨c, d, ?_⟩
  intro t
  have pos : 0 < ∑ i, w i * Real.exp (a i * t) :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
  rw [← eq t, Real.exp_log pos, he t]
  simp only [realPartSum, mul_comm t]

variable [Nonempty J]

theorem right_nonconstant (hw : ∀ i, 0 < w i) (ha : ∃ i j, a i ≠ a j)
    (hv : ∀ i, 0 < v i)
    (h : ∀ t : ℝ, Real.log (∑ i, w i * Real.exp (a i * t)) =
      r * Real.log (∑ j, v j * Real.exp (b j * t))) :
    ∃ i j, b i ≠ b j := by
  by_contra! hconst
  let k : J := Classical.arbitrary J
  have pos : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  apply log_not_affine hw ha
  refine ⟨r * b k, r * Real.log (∑ j, v j), ?_⟩
  intro t
  have eq : (∑ j, v j * Real.exp (b j * t)) = (∑ j, v j) * Real.exp (b k * t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hconst j k]
  rw [h, eq, Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem frequency_bounds (hw : ∀ i, 0 < w i) (ha : ∃ i j, a i ≠ a j)
    (hv : ∀ i, 0 < v i)
    (h : ∀ t : ℝ, Real.log (∑ i, w i * Real.exp (a i * t)) =
      r * Real.log (∑ j, v j * Real.exp (b j * t))) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p : ℝ) / q ∧
      0 < p ∧ p < Fintype.card (Set.range a) ∧ 0 < q ∧ q < Fintype.card (Set.range b) := by
  have hb := right_nonconstant hw ha hv h
  obtain ⟨m, hm, hm', u, c, hu, hc, he⟩ := indexSum_merge w a hw ha
  obtain ⟨n, hn, hn', z, d, hz, hd, hf⟩ := indexSum_merge v b hv hb
  have hg : ∀ t : ℝ, Real.log (realPartSum u c t) = r * Real.log (realPartSum z d t) := by
    intro t
    have ht := h t
    rw [he t, hf t] at ht
    simpa only [realPartSum, mul_comm t] using ht
  have e := expSum_diff_eq_of_real_log_ratio (by omega : 1 ≤ m) (by omega : 1 ≤ n) hu hz hg
  obtain ⟨p, q, cop, ratio, hp, hp', _, hq, hq', _⟩ :=
    expSum_diff_eq_forces_rational_coprime_bounds hm' hm.le hn' hn.le hc hu hd hz e
  exact ⟨p, q, cop, ratio, hp, by omega, hq, by omega⟩

theorem degree_of_logs (hw : ∀ i, 0 < w i) (ha : ∃ i j, a i ≠ a j)
    (hv : ∀ i, 0 < v i)
    (h : ∀ t : ℝ, Real.log (∑ i, w i * Real.exp (a i * t)) =
      r * Real.log (∑ j, v j * Real.exp (b j * t))) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p : ℝ) / q ∧
      0 < p ∧ p < Fintype.card I ∧ 0 < q ∧ q < Fintype.card J := by
  obtain ⟨p, q, cop, ratio, hp, lp, hq, lq⟩ := frequency_bounds hw ha hv h
  exact ⟨p, q, cop, ratio, hp, lp.trans_le (Fintype.card_range_le a), hq,
    lq.trans_le (Fintype.card_range_le b)⟩

end JointDegree