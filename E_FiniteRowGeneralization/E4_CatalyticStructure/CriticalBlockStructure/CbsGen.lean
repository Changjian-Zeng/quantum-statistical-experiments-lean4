import CbsGenStep

namespace CriticalBlockStructure
open QuantumCommon

variable {F : ℕ → ℕ → Prop} {a b : ℕ}

/-- A finite initial rectangle suffices. For longer blocks remove one step
and keep at most b units in the removed block. -/
theorem peak_generated (hs : BlockStable F) (hp : Peak F a b) : Generated F := by
  classical
  obtain ⟨N, hN⟩ := peak_step hs hp
  let B := Finset.range (N+a+1) ×ˢ Finset.range (b*(N+a)+1)
  let L := B.filter (fun x => F x.1 x.2)
  refine ⟨L, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  intro H _ hadd hL
  have small (n m : ℕ) (hn : n ≤ N+a) (hm : F n m) : H n m := by
    have h : m ≤ b*(N+a) := (Nat.le_mul_of_pos_left m hp.1).trans
      ((hp.2.2.2 n m hm).trans (Nat.mul_le_mul_left b hn))
    exact hL (n,m) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), Finset.mem_range.mpr (Nat.lt_succ_of_le h)⟩, hm⟩)
  intro n m hm
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hn : n ≤ N+a
    · exact small n m hn hm
    have ha := hp.1
    have hna : n-a+a = n := by omega
    have hrest : F (n-a) (m-b) := by
      rcases hN (n-a) m (by omega) (hna.symm ▸ hm) with h | h
      · rw [Nat.sub_eq_zero_of_le h]
        exact hs.empty _
      · exact h
    have h₁ := ih (n-a) (by omega) (m-b) hrest
    have h₂ := small a (min m b) (by omega) (hs.down hp.2.2.1 (min_le_right _ _))
    have e := hadd _ _ _ _ h₁ h₂
    rwa [hna, show m-b+min m b = m by omega] at e

/-- A positive feasible value forces some generator to have positive value.
The largest slope of these generators bounds their entire additive closure. -/
theorem generated_peak (hg : Generated F) (hz : ∀ m, F 0 m → m = 0)
    (hpos : ∃ n m, F n m ∧ 0 < m) : ∃ a b, Peak F a b := by
  obtain ⟨L, hL, hgen⟩ := hg
  let S := L.filter (fun x => 0 < x.2)
  have hs : S.Nonempty := by
    by_contra he
    have hall (x : ℕ × ℕ) (hx : x ∈ L) : x.2 = 0 :=
      Nat.eq_zero_of_not_pos (fun h => he ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩)
    obtain ⟨n, m, hf, hm⟩ := hpos
    have hm' := hgen (fun _ y => y = 0) rfl
      (fun _ _ _ _ h₁ h₂ => by rw [h₁, h₂, Nat.zero_add]) hall n m hf
    exact hm.ne' hm'
  have fst_pos (x : ℕ × ℕ) (hx : x ∈ S) : 0 < x.1 := by
    obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hx
    have hf := hL x hl
    exact Nat.pos_of_ne_zero fun he => hp.ne' (hz _ (he ▸ hf))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun x => (x.2 : ℚ) / x.1) hs
  have h₁ := fst_pos p hp
  obtain ⟨hl, h₂⟩ := Finset.mem_filter.mp hp
  refine ⟨p.1, p.2, h₁, h₂, hL p hl, ?_⟩
  refine hgen (fun n m => p.1*m ≤ p.2*n) (by simp) ?_ ?_
  · intro n m u v h g
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h g
  · intro x hx
    by_cases h : 0 < x.2
    · have hx' : x ∈ S := Finset.mem_filter.mpr ⟨hx, h⟩
      have h₃ : 0 < (x.1 : ℚ) := by exact_mod_cast fst_pos x hx'
      have h₄ : 0 < (p.1 : ℚ) := by exact_mod_cast h₁
      have hle := (div_le_div_iff₀ h₃ h₄).mp (hmax x hx')
      rw [Nat.mul_comm p.1]
      exact_mod_cast hle
    · rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero]
      exact Nat.zero_le _

end CriticalBlockStructure
