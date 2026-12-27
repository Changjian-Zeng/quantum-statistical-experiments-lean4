import AcoBase

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


variable {J : Type}

theorem f_path (W : J → ℝ) (t : ℝ) (f : J → J)
    (h : ∀ i, W (f i)-W i = t ∨ W (f i)-W i = t-1 ∨ W (f i)-W i = -1)
    (i : J) (n : ℕ) :
    ∃ p q : ℕ, q ≤ n ∧ n ≤ p+q ∧ W (f^[n] i)-W i = t*q-p := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih =>
    obtain ⟨p,q,hq,hp,he⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases h (f^[n] i) with a|a|a
    · refine ⟨p,q+1,by omega,by omega,?_⟩
      push_cast
      linarith
    · refine ⟨p+1,q+1,by omega,by omega,?_⟩
      push_cast
      linarith
    refine ⟨p+1,q,by omega,by omega,?_⟩
    push_cast
    linarith

theorem f_cycle [Fintype J] [Nonempty J] (f : J → J) :
    ∃ (i : J) (n : ℕ), 0 < n ∧ n ≤ Fintype.card J ∧ f^[n] i = i := by
  obtain ⟨i⟩ := ‹Nonempty J›
  obtain ⟨x,y,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card J+1) => f^[k.val] i) (by simp)
  have hs (a b : Fin (Fintype.card J+1)) (ha : a < b) (he : f^[a.val] i = f^[b.val] i) :
      ∃ (i : J) (n : ℕ), 0 < n ∧ n ≤ Fintype.card J ∧ f^[n] i = i := by
    refine ⟨f^[a.val] i, b.val-a.val, by omega,by omega,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact he.symm
  rcases lt_or_gt_of_ne h with h|h
  · exact hs x y h e
  exact hs y x h e.symm

theorem f_reduce {p q : ℕ} (hq : 0 < q) {t : ℝ} (he : t*q = p) :
    ∃ a b : ℕ, 0 < b ∧ a.Coprime b ∧ (a:ℝ)/b = t ∧ b ≤ q := by
  have hg := Nat.gcd_pos_of_pos_right p hq
  refine ⟨p / p.gcd q, q / p.gcd q, Nat.div_pos (Nat.gcd_le_right p hq) hg,
    Nat.coprime_div_gcd_div_gcd hg,?_, Nat.div_le_self _ _⟩
  rw [Nat.cast_div_charZero (Nat.gcd_dvd_left _ _),
    Nat.cast_div_charZero (Nat.gcd_dvd_right _ _),← he]
  field_simp

theorem f_rational [Fintype J] [Nonempty J] (W : J → ℝ) (t : ℝ)
    (h : ∀ i, ∃ j, W j-W i = t ∨ W j-W i = t-1 ∨ W j-W i = -1) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ (p:ℝ)/q = t ∧ q ≤ Fintype.card J := by
  choose f hf using h
  obtain ⟨i,n,hn,hc,hi⟩ := f_cycle f
  obtain ⟨p,q,hq,hp,he⟩ := f_path W t f hf i n
  rw [hi,sub_self,eq_comm,sub_eq_zero] at he
  have hq' : 0 < q := by
    by_contra! hm
    have hz : q = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at he
    have hp0 : p = 0 := by exact_mod_cast he.symm
    omega
  obtain ⟨a,b,hb,hg,hr,hl⟩ := f_reduce hq' he
  exact ⟨a,b,hb,hg,hr,hl.trans (hq.trans hc)⟩

end ArithmeticCriticalObstruction
