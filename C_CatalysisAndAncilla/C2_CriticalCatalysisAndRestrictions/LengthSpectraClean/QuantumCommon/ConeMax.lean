import QuantumCommon.BlockRate

/-! When a common bounding slope is attained at a positive output block,
a directed family of stable block relations has a greatest member.
For each output residue, minimize the slack from the bounding ray.
A finite number of shorter outputs may need separate witnesses. -/

namespace QuantumCommon

private theorem finite_key_cover {ι : Type} (F : ι → ℕ → ℕ → Prop)
    (hd : ∀ i j, ∃ k, ∀ n m, F i n m ∨ F j n m → F k n m)
    (i₀ : ι) (key : ℕ → ℕ)
    (hs : ∀ r, ∃ i, ∀ n m, key m = r → (∃ j, F j n m) → F i n m)
    (t : Finset ℕ) :
    ∃ k, ∀ n m, key m ∈ t → (∃ j, F j n m) → F k n m := by
  induction t using Finset.induction_on with
  | empty => exact ⟨i₀, fun n m h => by simp at h⟩
  | @insert r t _ ih =>
    obtain ⟨i, hi⟩ := hs r
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := hd i j
    refine ⟨k, fun n m hm h => hk n m ?_⟩
    rcases Finset.mem_insert.mp hm with he | ht
    · exact .inl (hi n m he h)
    · exact .inr (hj n m ht h)

private theorem pad_input {G : ℕ → ℕ → Prop} (s : BlockStable G)
    {x n m : ℕ} (h : G x m) (hle : x ≤ n) : G n m := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact s.add h (s.empty u)

private theorem residue_fill {G : ℕ → ℕ → Prop} (s : BlockStable G)
    {a b x y n m : ℕ} (hb : 0 < b) (hperiod : G a b) (hbase : G x y)
    (hle : y ≤ m) (hmod : y % b = m % b)
    (hcap : a * m ≤ b * n) (hmin : b * x - a * y ≤ b * n - a * m) : G n m := by
  have hall : ∀ t, G (x + a * t) (y + b * t) := by
    intro t
    induction t with
    | zero => simpa using hbase
    | succ t ih =>
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
      exact s.add ih hperiod
  have hex : ∃ t, m = y + b * t := by
    refine ⟨m / b - y / b, ?_⟩
    rw [Nat.mul_sub]
    have h₁ := Nat.mod_add_div y b
    have h₂ := Nat.mod_add_div m b
    omega
  obtain ⟨t, rfl⟩ := hex
  apply pad_input s (hall t)
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Nat.mul_add b x, Nat.mul_left_comm b a t]
  rw [Nat.mul_add a y] at hcap hmin
  omega

/-- One index simultaneously realizes every attainable input/output pair.
The slope bound and its witness refer to the union, not to each member
separately. The output size of the witness is positive. -/
theorem cone_max {ι : Type} (F : ι → ℕ → ℕ → Prop)
    (st : ∀ i, BlockStable (F i))
    (hd : ∀ i j, ∃ k, ∀ n m, F i n m ∨ F j n m → F k n m)
    (a b : ℕ) (hb : 0 < b)
    (cap : ∀ i n m, F i n m → a * m ≤ b * n)
    (hit : ∃ i, F i a b) :
    ∃ k, ∀ n m, (∃ i, F i n m) ↔ F k n m := by
  classical
  obtain ⟨i₀, h₀⟩ := hit
  have hone : ∀ r : ℕ, ∃ i, ∀ n m, m = r → (∃ j, F j n m) → F i n m := by
    intro r
    by_cases hr : ∃ x, ∃ j, F j x r
    · obtain ⟨i, hi⟩ := Nat.find_spec hr
      exact ⟨i, fun n m he h => by
        subst m
        exact pad_input (st i) hi (Nat.find_min' hr h)⟩
    · exact ⟨i₀, fun n m he h => (hr ⟨n, he ▸ h⟩).elim⟩
  have hres : ∀ r : ℕ, ∃ i, ∀ n m, m % b = r → (∃ j, F j n m) → F i n m := by
    intro r
    by_cases hr : ∃ d : ℕ, ∃ x y, y % b = r ∧ (∃ i, F i x y) ∧ d = b * x - a * y
    · obtain ⟨x, y, hy, ⟨i, hi⟩, he⟩ := Nat.find_spec hr
      obtain ⟨j, hj⟩ := finite_key_cover F hd i₀ id hone (Finset.range y)
      obtain ⟨k, hk⟩ := hd i₀ i
      obtain ⟨l, hl⟩ := hd k j
      refine ⟨l, fun n m hm h => hl n m ?_⟩
      rcases lt_or_ge m y with hs | hs
      · exact .inr (hj n m (Finset.mem_range.mpr hs) h)
      · obtain ⟨z, hz⟩ := h
        refine .inl (residue_fill (st k) hb (hk a b (.inl h₀)) (hk x y (.inr hi))
          hs (hy.trans hm.symm) (cap z n m hz) ?_)
        rw [← he]
        exact Nat.find_min' hr ⟨n, m, hm, ⟨z, hz⟩, rfl⟩
    · exact ⟨i₀, fun n m hm h => (hr ⟨_, n, m, hm, h, rfl⟩).elim⟩
  obtain ⟨k, hk⟩ := finite_key_cover F hd i₀ (fun m => m % b) hres (Finset.range b)
  exact ⟨k, fun n m => ⟨hk n m (Finset.mem_range.mpr (Nat.mod_lt m hb)), fun h => ⟨k, h⟩⟩⟩

end QuantumCommon
