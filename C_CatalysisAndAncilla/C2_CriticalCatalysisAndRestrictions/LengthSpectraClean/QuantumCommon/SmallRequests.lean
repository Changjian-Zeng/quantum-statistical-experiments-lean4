import QuantumCommon.FullFiber

/-! A finite subfamily suffices for an arbitrary set of exact requests.
The subfamily is chosen independently of the dimension and the register.
No decision procedure for membership in the original family is assumed. -/

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {d : ℕ} {X Y : Experiment 2 d}

theorem Realizes.first_free (r : Realizes S X Y) :
    0 < minCatDim S 1 ∧ minCatDim S 1 ∈ S := by
  obtain ⟨_, hk, _⟩ := r.witness 1 (by decide)
  have hp : 0 < minCatDim S 1 := hk.1
  refine ⟨hp, ?_⟩
  by_cases hs : ∃ a ∈ S, 0 < a
  · simpa using minCatDim_mul_mem hs 1
  · have h : ¬ ∃ k : ℕ, 0 < k ∧ k * 1 ∈ S := by
      rintro ⟨k, hk, hmem⟩
      exact hs ⟨k, by simpa using hmem, hk⟩
    rw [minCatDim, dite_eq_right h] at hp
    exact (Nat.lt_irrefl _ hp).elim

private theorem small_residues (P : ℕ → Prop) (a : ℕ) (ha : 0 < a) :
    ∃ F : Finset ℕ, F.card ≤ a - 1 ∧ (∀ x ∈ F, P x) ∧
      ∀ n, P n → ∃ x, (x = 0 ∨ x ∈ F) ∧ x ≤ n ∧ x % a = n % a := by
  classical
  let D (i : ℕ) := ∃ n, P n ∧ n % a = i
  let I := ((Finset.range a).erase 0).filter D
  let f (i : ℕ) := if h : D i then Nat.find h else 0
  have spec (i : ℕ) (h : D i) : P (f i) ∧ f i % a = i := by
    simp only [f, dite_eq_left h]
    exact Nat.find_spec h
  refine ⟨I.image f, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (spec i (Finset.mem_filter.mp hi).2).1
  · intro n hn
    by_cases hz : n % a = 0
    · exact ⟨0, .inl rfl, Nat.zero_le _, by simp [hz]⟩
    have h : D (n % a) := ⟨n, hn, rfl⟩
    have hi : n % a ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hz, Finset.mem_range.mpr (Nat.mod_lt _ ha)⟩, h⟩
    refine ⟨_, .inr (Finset.mem_image_of_mem f hi), ?_, (spec _ h).2⟩
    simp only [f, dite_eq_left h]
    exact Nat.find_min' h ⟨hn, rfl⟩

/-- All non-expanding requests reduce to at most a-1 diagonal tests.
Residue zero is free, and only the earliest request of each other residue matters. -/
theorem Realizes.small_diagonal (r : Realizes S X Y) (T : ℕ → ℕ → Prop)
    (cap : ∀ n m, T n m → m ≤ n) :
    ∃ F : Finset ℕ, F.card ≤ minCatDim S 1 - 1 ∧ (∀ x ∈ F, T x x) ∧
      ∀ c (K : Experiment 2 c), PairwiseAux K →
        ((∀ n m, T n m → fixedBlocks X Y K n m) ↔
          ∀ x ∈ F, fixedBlocks X Y K x x) := by
  let a := minCatDim S 1
  obtain ⟨ha, hs⟩ := r.first_free
  obtain ⟨F, hF, hT, hcover⟩ := small_residues (fun n => T n n) a ha
  refine ⟨F, hF, hT, fun c K hk => ⟨fun g x hx => g x x (hT x hx), ?_⟩⟩
  intro g
  apply (r.requests_iff hk T).mpr
  refine ⟨cap, fun n hn => ?_⟩
  obtain ⟨x, hx, hle, he⟩ := hcover n hn
  have base : fixedBlocks X Y K x x := by
    rcases hx with rfl | hx
    · exact (fixed_stable X Y K (fun i => (r.hx i).2) (fun i => (r.hy i).2)).empty 0
    · exact g x hx
  have free : (n / a - x / a) * a ∈ S := by
    rw [← smul_eq_mul]
    exact nsmul_mem hs _
  have eq : x * 1 + (n / a - x / a) * a = n := by
    rw [Nat.mul_one, Nat.mul_comm _ a, Nat.mul_sub]
    have hxdiv := Nat.mod_add_div x a
    have hndiv := Nat.mod_add_div n a
    omega
  simpa only [eq] using r.extend_fixed base 1 _ free

/-- An expanding request is a singleton obstruction. Otherwise the
certificate can be taken entirely from the requested diagonal. -/
theorem Realizes.small_requests (r : Realizes S X Y) (T : ℕ → ℕ → Prop) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ max 1 (minCatDim S 1 - 1) ∧
      (∀ p ∈ F, T p.1 p.2) ∧ ∀ c (K : Experiment 2 c), PairwiseAux K →
        ((∀ n m, T n m → fixedBlocks X Y K n m) ↔
          ∀ p ∈ F, fixedBlocks X Y K p.1 p.2) := by
  by_cases cap : ∀ n m, T n m → m ≤ n
  · obtain ⟨F, hf, ht, h⟩ := r.small_diagonal T cap
    refine ⟨F.image (fun x => (x,x)),
      Finset.card_image_le.trans (hf.trans (le_max_right _ _)), ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact ht x hx
    · intro c K hk
      simpa only [Finset.forall_mem_image] using h c K hk
  · push Not at cap
    obtain ⟨n, m, ht, hlt⟩ := cap
    refine ⟨{(n,m)}, by simp, ?_, ?_⟩
    · simpa using ht
    · intro c K hk
      exact iff_of_false (fun f => hlt.not_ge (r.ceiling hk (f n m ht)))
        (fun f => hlt.not_ge (r.ceiling hk (f (n,m) (by simp))))

end QuantumCommon
