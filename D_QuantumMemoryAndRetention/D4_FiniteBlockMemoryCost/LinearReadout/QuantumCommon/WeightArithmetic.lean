import QuantumCommon.WeightListRank

/-! Count coincident weights once. Ratios two and three give a
collision-free rectangular family at arbitrary block lengths. -/
namespace QuantumCommon
open Matrix

private theorem three_power_odd (b : ℕ) : 3^b % 2 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private theorem two_exponent_equal (a b c d : ℕ)
    (h : 2^a * 3^b = 2^c * 3^d) : a = c := by
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => rfl
    | succ c =>
      rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at h
      have ho := three_power_odd b
      rw [h] at ho
      omega
  | succ a ih =>
    cases c with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at h
      have ho := three_power_odd d
      rw [← h] at ho
      omega
    | succ c =>
      rw [pow_succ', pow_succ', Nat.mul_assoc, Nat.mul_assoc] at h
      exact congrArg Nat.succ (ih c (Nat.mul_left_cancel (by decide : 0 < 2) h))

theorem two_three_injective (n m : ℕ) :
    Function.Injective (fun z : Fin (n+1) × Fin (m+1) => (2:ℝ)^z.1.val * 3^z.2.val) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (2:ℝ)^a.val * 3^b.val = 2^c.val * 3^d.val at h
  have hnat : (2:ℕ)^a.val * 3^b.val = 2^c.val * 3^d.val := by exact_mod_cast h
  have ha : a = c := Fin.ext (two_exponent_equal _ _ _ _ hnat)
  subst c
  have hb := mul_left_cancel₀ (show (2:ℝ)^a.val ≠ 0 by positivity) h
  exact Prod.ext rfl (Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 3)).injective hb))

/-- The image of the ratio map suffices, even when the indexing
family contains repetitions. -/
theorem weight_list_image_rank {α ι κ : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {k : ℕ} {p : ι → ℝ} {Q : Matrix ι ι ℂ} {R : ℝ} {f : α → ℝ}
    (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 < f i)
    (hm : maximalRatio p Q R)
    (hprof : weightList f p Q (weightMask p Q R))
    (L : κ → Matrix ι ι ℂ) (hu : ∑ j, L j * (L j)ᴴ = 1)
    (hk : ∀ j, (L j).rank ≤ k)
    (hc : ∀ j t, L j * weightMask p Q t = weightMask p Q t * L j) :
    (Finset.univ.image f).card ≤ k := by
  let S := Finset.univ.image f
  have hs (t : S) : 0 < t.val := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp t.property
    exact he ▸ hf i
  have hw : weightList (fun t : S => t.val) p Q (weightMask p Q R) := by
    intro v hv hn s hh t
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp t.property
    simpa only [he] using hprof v hv hn s hh i
  have h := weight_list_rank hp hs Subtype.val_injective hm hw L hu hk hc
  simpa only [Fintype.card_coe] using h

end QuantumCommon
