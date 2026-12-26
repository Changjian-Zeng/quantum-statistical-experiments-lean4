import QuantumCommon.IndexDegreeFamily

/-! Interpolation of joint exponential sums by samples of bounded total degree. -/
noncomputable section
namespace QuantumCommon
open scoped Classical
variable {ι τ : Type} [Fintype ι] [Fintype τ]

/-- A grid of mesh 1/(N+1). The samples of total degree below N are inside the simplex. -/
def indexDegree_sample (N : ℕ) (k : τ → ℕ) (t : τ) : ℝ :=
  (k t : ℝ) / ((N : ℝ) + 1)

private def indexDegree_bump (k : τ → ℕ) (u t : τ) : ℕ :=
  k t + if t = u then 1 else 0

private theorem indexDegree_bump_sum (k : τ → ℕ) (u : τ) :
    (∑ t, indexDegree_bump k u t) = (∑ t, k t) + 1 := by
  simp [indexDegree_bump, Finset.sum_add_distrib]

private def indexDegree_character (s a : τ → ℝ) : ℝ :=
  Real.exp (∑ t, s t * a t)

private theorem indexDegree_character_bump (N : ℕ) (k : τ → ℕ) (a : τ → ℝ) (u : τ) :
    indexDegree_character (indexDegree_sample N (indexDegree_bump k u)) a =
      indexDegree_character (indexDegree_sample N k) a * Real.exp (a u / ((N : ℝ) + 1)) := by
  unfold indexDegree_character
  rw [← Real.exp_add]
  apply congrArg Real.exp
  simp only [indexDegree_sample, indexDegree_bump, Nat.cast_add, add_div, add_mul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single u]
  · simp [div_eq_mul_inv, mul_comm]
  · intro t _ ht
    simp [ht]
  · simp

/-- Kill a nonmatching atom by one coordinate difference, losing one degree. -/
private theorem indexDegree_eliminate (N : ℕ) (a : ι → τ → ℝ) (x : τ → ℝ) (S : Finset ι)
    (w : ι → ℝ) (hs : ∀ i ∈ S, a i ≠ x)
    (hz : ∀ i, i ∉ S → a i ≠ x → w i = 0)
    (h : ∀ k : τ → ℕ, (∑ t, k t) ≤ S.card →
      (∑ i, w i * indexDegree_character (indexDegree_sample N k) (a i)) = 0) :
    (∑ i with a i = x, w i) = 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    have he : (∑ i, w i) = 0 := by
      simpa [indexDegree_character, indexDegree_sample] using
        h (fun _ => 0) (by simp)
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    by_cases hi : a i = x
    · simp [hi]
    · simp [hi, hz i (by simp) hi]
  | @insert j S hj ih =>
    obtain ⟨u,hu⟩ := Function.ne_iff.mp (hs j (Finset.mem_insert_self _ _))
    let f := fun y : τ → ℝ => Real.exp (y u / ((N : ℝ) + 1))
    let v := fun i => (f (a i) - f (a j)) * w i
    have hv : (∑ i with a i = x, v i) = 0 := by
      refine ih v (fun i hi => hs i (Finset.mem_insert_of_mem hi)) ?_ ?_
      · intro i hi hx
        by_cases he : i = j
        · simp [v, he]
        · simp [v, hz i (by simp [he, hi]) hx]
      · intro k hk
        rw [Finset.card_insert_of_notMem hj] at h
        have hk' := h (indexDegree_bump k u) (by rw [indexDegree_bump_sum]; exact Nat.succ_le_succ hk)
        have hk'' := h k (hk.trans (Nat.le_succ _))
        calc
          _ = (∑ i, w i * indexDegree_character (indexDegree_sample N (indexDegree_bump k u)) (a i)) -
                f (a j) * ∑ i, w i * indexDegree_character (indexDegree_sample N k) (a i) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [indexDegree_character_bump]
            unfold v f
            ring
          _ = 0 := by rw [hk', hk'', mul_zero, sub_zero]
    have hd : f x - f (a j) ≠ 0 := by
      intro he
      have hp : (N : ℝ) + 1 ≠ 0 := by positivity
      exact hu ((div_left_inj₀ hp).mp (Real.exp_injective (sub_eq_zero.mp he))).symm
    apply (mul_eq_zero.mp (show (f x - f (a j)) * (∑ i with a i = x, w i) = 0 from ?_)).resolve_left hd
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hv
    intro i hi
    unfold v
    rw [(Finset.mem_filter.mp hi).2]

private theorem indexDegree_character_total (N : ℕ) (a : ι → τ → ℝ) (w : ι → ℝ)
    (hN : Fintype.card ι ≤ N)
    (h : ∀ k : τ → ℕ, (∑ t, k t) < N →
      (∑ i, w i * indexDegree_character (indexDegree_sample N k) (a i)) = 0) (s : τ → ℝ) :
    (∑ i, w i * indexDegree_character s (a i)) = 0 := by
  let S := Finset.univ.image a
  rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := S)
    (fun i hi => Finset.mem_image_of_mem a hi)]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
  let B := Finset.univ.filter fun i => a i ≠ x
  have hB : B.card < N := by
    suffices B.card < Finset.univ.card (α := ι) from
      this.trans_le (by simpa using hN)
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    exact (Finset.mem_filter.mp (hsub (Finset.mem_univ j))).2 hj
  have hz := indexDegree_eliminate N a x B w (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi hne => (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)).elim)
    (fun k hk => h k (hk.trans_lt hB))
  calc
    _ = (∑ i with a i = x, w i) * indexDegree_character s x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [hz, zero_mul]

variable {κ : Type} [Fintype κ]

/-- Samples of total degree less than the combined number of atoms determine every reading.
Neither full support nor a normalization condition is needed for this interpolation step. -/
theorem indexDiagReading_of_samples (w : ι → ℝ) (X : τ → ι → ℝ)
    (v : κ → ℝ) (Y : τ → κ → ℝ) {N : ℕ} (hN : Fintype.card ι + Fintype.card κ ≤ N)
    (h : ∀ k : τ → ℕ, (∑ t, k t) < N →
      indexDiagReading w X (indexDegree_sample N k) = indexDiagReading v Y (indexDegree_sample N k))
    (s : τ → ℝ) : indexDiagReading w X s = indexDiagReading v Y s := by
  let a : ι ⊕ κ → τ → ℝ := Sum.elim (fun i t => Real.log (X t i / w i))
    (fun j t => Real.log (Y t j / v j))
  let c : ι ⊕ κ → ℝ := Sum.elim w (fun j => -v j)
  have he (u : τ → ℝ) : (∑ i, c i * indexDegree_character u (a i)) =
      indexDiagReading w X u - indexDiagReading v Y u := by
    rw [Fintype.sum_sum_type]
    simp only [c, a, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg, indexDegree_character, indexDiagReading]
  apply sub_eq_zero.mp
  rw [← he]
  apply indexDegree_character_total N a c (by simpa using hN)
  intro k hk
  rw [he, h k hk, sub_self]

end QuantumCommon
