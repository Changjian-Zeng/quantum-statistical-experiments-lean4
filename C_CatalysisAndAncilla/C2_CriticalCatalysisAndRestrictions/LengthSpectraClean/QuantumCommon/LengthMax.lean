import QuantumCommon.BlockRate

/-! Directed families of additive sets of natural lengths.
Once one positive period is available, finitely many residue minima suffice.
No order or finiteness assumption on the set of indices is used. -/

namespace QuantumCommon

private theorem length_fill {T : ℕ → Prop}
    (ha : ∀ n m, T n → T m → T (n + m)) {p m n : ℕ}
    (hp : T p) (hm : T m) (hle : m ≤ n) (heq : m % p = n % p) : T n := by
  have hall : ∀ q, T (m + p * q) := by
    intro q
    induction q with
    | zero => simpa using hm
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ha _ _ ih hp
  have he : n = m + p * (n / p - m / p) := by
    rw [Nat.mul_sub]
    have h₁ := Nat.mod_add_div m p
    have h₂ := Nat.mod_add_div n p
    omega
  exact he.symm ▸ hall (n / p - m / p)

/-- A nonempty directed family of additive submonoids of natural lengths
has a member attaining its union. In particular the attaining index
is fixed before the length is chosen. -/
theorem length_max {ι : Type} [Nonempty ι] (S : ι → ℕ → Prop)
    (hz : ∀ i, S i 0)
    (ha : ∀ i n m, S i n → S i m → S i (n + m))
    (hd : ∀ i j, ∃ k, ∀ n, S i n ∨ S j n → S k n) :
    ∃ k, ∀ n, (∃ i, S i n) ↔ S k n := by
  classical
  by_cases hpos : ∃ p : ℕ, 0 < p ∧ ∃ i, S i p
  · obtain ⟨p, hp, i, hi⟩ := hpos
    have hfin : ∀ t : Finset ℕ,
        ∃ k, S k p ∧ ∀ n, n % p ∈ t → (∃ j, S j n) → S k n := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨i, hi, fun n h => by simp at h⟩
      | @insert r t _ ih =>
        obtain ⟨k, hkp, hkt⟩ := ih
        by_cases hr : ∃ m : ℕ, m % p = r ∧ ∃ j, S j m
        · obtain ⟨hm, j, hj⟩ := Nat.find_spec hr
          obtain ⟨l, hl⟩ := hd k j
          have hlp := hl p (.inl hkp)
          refine ⟨l, hlp, fun n hn hx => ?_⟩
          rcases Finset.mem_insert.mp hn with he | ht
          · exact length_fill (ha l) hlp (hl _ (.inr hj))
              (Nat.find_min' hr ⟨he, hx⟩) (hm.trans he.symm)
          · exact hl n (.inl (hkt n ht hx))
        · refine ⟨k, hkp, fun n hn hx => ?_⟩
          rcases Finset.mem_insert.mp hn with he | ht
          · exact (hr ⟨n, he, hx⟩).elim
          · exact hkt n ht hx
    obtain ⟨k, _, hk⟩ := hfin (Finset.range p)
    exact ⟨k, fun n => ⟨hk n (Finset.mem_range.mpr (Nat.mod_lt n hp)), fun h => ⟨k, h⟩⟩⟩
  · obtain ⟨k⟩ := (inferInstance : Nonempty ι)
    refine ⟨k, fun n => ⟨fun h => ?_, fun hn => ⟨k, hn⟩⟩⟩
    have hzero : n = 0 := by
      by_contra hn
      exact hpos ⟨n, Nat.pos_of_ne_zero hn, h⟩
    exact hzero.symm ▸ hz k

end QuantumCommon
