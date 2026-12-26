import QuantumCommon.ProductTight

/-! At most one requested length per distinct prime of the period suffices
to test all common divisors of that period. The chosen subfamily need not
preserve the success of each individual auxiliary. -/
namespace QuantumCommon

theorem prime_upper (g : ℕ) (hg : 0 < g) (T : ℕ → Prop) :
    ∃ F : Finset ℕ, F.card ≤ g.primeFactors.card ∧ (∀ x ∈ F, T x) ∧
      ∀ h : ℕ, h ∣ g → ((∀ n, T n → h ∣ n) ↔ ∀ n ∈ F, h ∣ n) := by
  classical
  by_cases ht : ∃ n, T n
  swap
  · refine ⟨∅, by simp, by simp, fun h _ => ⟨fun _ _ hx => ?_, fun _ n hn => ?_⟩⟩
    · simp at hx
    · exact (ht ⟨n, hn⟩).elim
  -- GCD truncates every exponent, including for the length zero.
  let v (p n : ℕ) := (Nat.gcd g n).factorization p
  have pick (p : ℕ) : ∃ x, T x ∧ ∀ n, T n → v p x ≤ v p n := by
    have ex : ∃ a, ∃ n, T n ∧ v p n = a := ⟨_, ht.choose, ht.choose_spec, rfl⟩
    obtain ⟨x, hx, he⟩ := Nat.find_spec ex
    exact ⟨x, hx, fun n hn => he.le.trans (Nat.find_min' ex ⟨n, hn, rfl⟩)⟩
  choose f hf hmin using pick
  let F := g.primeFactors.image f
  have sub (x : ℕ) (hx : x ∈ F) : T x := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf p
  refine ⟨F, Finset.card_image_le, sub, fun h hd => ⟨fun a n hn => a n (sub n hn), ?_⟩⟩
  intro test n hn
  have hp := (Nat.pos_of_dvd_of_pos hd hg).ne'
  have hp' (m : ℕ) := (Nat.gcd_pos_of_pos_left m hg).ne'
  apply dvd_trans _ (Nat.gcd_dvd_right g n)
  apply (Nat.factorization_le_iff_dvd hp (hp' n)).mp
  intro p
  by_cases hpg : p ∈ g.primeFactors
  · have hit := test (f p) (Finset.mem_image_of_mem f hpg)
    have hu := (Nat.factorization_le_iff_dvd hp (hp' (f p))).mpr (Nat.dvd_gcd hd hit)
    exact (hu p).trans (hmin p n hn)
  · have hz : g.factorization p = 0 := by
      by_contra hne
      exact hpg (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    have hu := (Nat.factorization_le_iff_dvd hp hg.ne').mpr hd p
    exact hu.trans (hz.le.trans (Nat.zero_le _))

theorem prime_fullIndex (g : ℕ) (hg : 0 < g) (T : ℕ → Prop) :
    ∃ F : Finset ℕ, F.card ≤ g.primeFactors.card ∧ (∀ x ∈ F, T x) ∧
      ∀ b, FullIndex T g b ↔ FullIndex (fun n => n ∈ F) g b := by
  obtain ⟨F, hc, ht, e⟩ := prime_upper g hg T
  refine ⟨F, hc, ht, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨h, hd, hb, cov⟩
    exact ⟨h, hd, hb, (e h hd).mp cov⟩
  · rintro ⟨h, hd, hb, cov⟩
    exact ⟨h, hd, hb, (e h hd).mpr cov⟩

end QuantumCommon
