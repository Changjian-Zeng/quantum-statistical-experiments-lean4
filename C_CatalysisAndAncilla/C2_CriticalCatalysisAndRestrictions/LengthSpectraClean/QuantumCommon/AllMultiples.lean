import QuantumCommon.JointMultiple
import QuantumCommon.ProductTight
import QuantumCommon.Distinction

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g d : ℕ} {X Y : Experiment 2 d}

/-- With no exceptional prefix, take a common multiple across *all*
requests, including infinite sets and an empty test. -/
theorem pure_multiple (p : LengthPeriod S g 0) (T : ℕ → Prop) (b : ℕ) :
    FullIndex T g b ↔ ∃ k : ℕ, 0 < k ∧ k ≤ b ∧ ∀ n, T n → minCatDim S n ∣ k := by
  constructor
  · rintro ⟨h,hd,hb,hm⟩
    have hh := Nat.pos_of_dvd_of_pos hd p.pos
    refine ⟨g/h,Nat.div_pos (Nat.le_of_dvd p.pos hd) hh,hb,?_⟩
    intro n ht
    rw [p.multiple_iff (Nat.zero_le _)]
    have he := mul_dvd_mul (dvd_refl (g/h)) (hm n ht)
    rwa [Nat.div_mul_cancel hd] at he
  · rintro ⟨k,hk,hb,hm⟩
    let h := g / Nat.gcd g k
    have eq : h * Nat.gcd g k = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g k)
    have hd : h ∣ g := ⟨_,eq.symm⟩
    have hh := Nat.pos_of_dvd_of_pos hd p.pos
    refine ⟨h,hd,?_,?_⟩
    · rw [Nat.div_eq_of_eq_mul_right hh eq.symm]
      exact (Nat.le_of_dvd hk (Nat.gcd_dvd_right g k)).trans hb
    · intro n ht
      unfold h
      rw [index_dvd_iff p.pos,Nat.mul_comm n k]
      exact (p.multiple_iff (Nat.zero_le _) k).mp (hm n ht)

theorem Realizes.all_multiples (r : Realizes S X Y) (p : LengthPeriod S g 0)
    (T : ℕ → Prop) (b : ℕ) :
    diagonalDimensionBound X Y T b ↔ ∃ k : ℕ, 0 < k ∧ k ≤ b ∧ ∀ n, T n → minCatDim S n ∣ k :=
  (r.full_demand p T b).1.trans (pure_multiple p T b)

/-- In particular the best joint bound on two lengths is the LCM.
No assumption that the lengths or their costs are coprime is used. -/
theorem Realizes.lcm_bound (r : Realizes S X Y) (p : LengthPeriod S g 0)
    (u v b : ℕ) :
    diagonalDimensionBound X Y (fun n => n = u ∨ n = v) b ↔
      Nat.lcm (minCatDim S u) (minCatDim S v) ≤ b := by
  rw [r.all_multiples p]
  constructor
  · rintro ⟨k,hk,hb,hm⟩
    exact (Nat.le_of_dvd hk (Nat.lcm_dvd (hm u (.inl rfl)) (hm v (.inr rfl)))).trans hb
  · intro hb
    refine ⟨_,Nat.lcm_pos (minCatDim_pos p.nontrivial u) (minCatDim_pos p.nontrivial v),hb,?_⟩
    rintro n (rfl|rfl)
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _

end QuantumCommon
