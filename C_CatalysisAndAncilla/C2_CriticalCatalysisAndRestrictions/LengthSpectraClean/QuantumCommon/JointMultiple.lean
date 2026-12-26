import QuantumCommon.TailDemand

/-! A resource index is a divisor, not merely an upper bound. We compare
the *least possible dimension* to a common multiple, not the dimension
of every feasible catalyst to a multiple. -/
namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g N d : ℕ} {X Y : Experiment 2 d}

theorem index_dvd_iff (hg : 0 < g) (n k : ℕ) :
    g / Nat.gcd g n ∣ k ↔ g ∣ k*n := by
  let a := Nat.gcd g n
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ hg
  have eq : g / a * a = g := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  constructor
  · intro hd
    have he := mul_dvd_mul hd (Nat.gcd_dvd_right g n)
    rwa [eq] at he
  · intro hd
    have he : g ∣ k*a := by
      unfold a
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_left _ _) hd
    apply Nat.dvd_of_mul_dvd_mul_right ha
    rwa [eq]

theorem LengthPeriod.multiple_iff (p : LengthPeriod S g N) {n : ℕ} (hn : N ≤ n)
    (k : ℕ) : minCatDim S n ∣ k ↔ g ∣ k*n := by
  rw [p.cost n hn, index_dvd_iff p.pos]

theorem tailIndex_multiple (p : LengthPeriod S g N) (T : ℕ → Prop) (b : ℕ) :
    TailIndex T g b ↔ ∃ k : ℕ, 0 < k ∧ k ≤ b ∧
      ∃ M : ℕ, ∀ n, M ≤ n → T n → minCatDim S n ∣ k := by
  constructor
  · rintro ⟨h,hd,hb,M,hm⟩
    have hh := Nat.pos_of_dvd_of_pos hd p.pos
    refine ⟨g/h,Nat.div_pos (Nat.le_of_dvd p.pos hd) hh,hb,max N M,?_⟩
    intro n hn ht
    rw [p.multiple_iff (le_of_max_le_left hn)]
    have he := mul_dvd_mul (dvd_refl (g/h)) (hm n (le_of_max_le_right hn) ht)
    rwa [Nat.div_mul_cancel hd] at he
  · rintro ⟨k,hk,hb,M,hm⟩
    have hd := Nat.gcd_dvd_left g k
    have eq := Nat.div_mul_cancel hd
    have hh : 0 < g / Nat.gcd g k :=
      Nat.div_pos (Nat.le_of_dvd p.pos hd) (Nat.gcd_pos_of_pos_left _ p.pos)
    refine ⟨g / Nat.gcd g k,⟨_,eq.symm⟩,?_,max N M,?_⟩
    · have hq : g / (g / Nat.gcd g k) = Nat.gcd g k := by
        exact Nat.div_eq_of_eq_mul_right hh eq.symm
      rw [hq]
      exact (Nat.le_of_dvd hk (Nat.gcd_dvd_right g k)).trans hb
    · intro n hn ht
      rw [index_dvd_iff p.pos, Nat.mul_comm n k]
      exact (p.multiple_iff (le_of_max_le_left hn) k).mp (hm _ (le_of_max_le_right hn) ht)

/-- For a fixed sufficiently late family, a dimension bound works precisely when it permits
a positive common multiple of all the individual costs in that tail. -/
theorem Realizes.joint_multiple (r : Realizes S X Y) (p : LengthPeriod S g N)
    (T : ℕ → Prop) (b : ℕ) (late : ∀ n, T n → (g+g*N)*g+N ≤ n) :
    (∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n, T n → fixedBlocks X Y K n n) ↔
    ∃ k : ℕ, 0 < k ∧ k ≤ b ∧ ∀ n, T n → minCatDim S n ∣ k := by
  have hn : ∀ n, T n → N ≤ n := fun n ht => (Nat.le_add_left _ _).trans (late n ht)
  constructor
  · rintro ⟨_,hb,K,hk,hf⟩
    obtain ⟨h,_,q,hd,hh⟩ := r.period_lower p hk
    refine ⟨g/h,Nat.div_pos (Nat.le_of_dvd p.pos hd) q.pos,hh.trans hb,?_⟩
    intro n ht
    rw [p.multiple_iff (hn n ht)]
    have he := mul_dvd_mul (dvd_refl (g/h)) (q.divides n (hf n ht))
    rwa [Nat.div_mul_cancel hd] at he
  · rintro ⟨k,hk,hb,hm⟩
    let h := g / Nat.gcd g k
    have eq : h * Nat.gcd g k = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g k)
    have hd : h ∣ g := ⟨_,eq.symm⟩
    have hh := Nat.pos_of_dvd_of_pos hd p.pos
    obtain ⟨K,hK,_,hf⟩ := r.progression p hd
    refine ⟨g/h,?_,K,faithful_aux_pairwise hK,?_⟩
    · rw [Nat.div_eq_of_eq_mul_right hh eq.symm]
      exact (Nat.le_of_dvd hk (Nat.gcd_dvd_right g k)).trans hb
    · intro n ht
      apply hf n
      · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right
          (Nat.le_of_dvd p.pos hd) _)) _) (late n ht)
      · unfold h
        rw [index_dvd_iff p.pos,Nat.mul_comm n k]
        exact (p.multiple_iff (hn n ht) k).mp (hm n ht)

end QuantumCommon
