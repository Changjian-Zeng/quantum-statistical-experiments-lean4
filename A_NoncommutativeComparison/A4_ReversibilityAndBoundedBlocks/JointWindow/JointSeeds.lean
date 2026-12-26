import Mathlib

namespace LieMemory

theorem line_increment {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    {h n₀ m₀ n m : ℕ} (base : p*n₀ = q*m₀+h) (point : p*n = q*m+h) (le : n₀ ≤ n) :
    ∃ L : ℕ, n = n₀+q*L ∧ m = m₀+p*L := by
  have rise : p*(n-n₀) = q*(m-m₀) := by
    rw [Nat.mul_sub,Nat.mul_sub,point,base,Nat.add_sub_add_right]
  have div : q ∣ p*(n-n₀) := ⟨m-m₀,rise⟩
  obtain ⟨L,hL⟩ := hc.symm.dvd_of_dvd_mul_left div
  have nrep : n = n₀+q*L := by omega
  have mle : m₀ ≤ m := Nat.le_of_mul_le_mul_left (by
    have t := mul_le_mul_of_nonneg_left le hp.le
    omega) hq
  have step : m-m₀ = p*L := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [← rise,hL,Nat.mul_left_comm]
  exact ⟨L,nrep,by omega⟩

theorem first_seed (P : ℕ → ℕ → ℕ → Prop) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) (h : ℕ)
    (live : ∃ n m k, p*n = q*m+h ∧ P n m k) :
    ∃ n₀ m₀ k₀, p*n₀ = q*m₀+h ∧ P n₀ m₀ k₀ ∧
      (∀ n m k, p*n = q*m+h → P n m k → n₀ ≤ n) ∧
      ∀ n m, p*n = q*m+h → n₀ ≤ n → ∃ L : ℕ, n = n₀+q*L ∧ m = m₀+p*L := by
  classical
  obtain ⟨m₀,k₀,base,poss⟩ := Nat.find_spec live
  exact ⟨Nat.find live,m₀,k₀,base,poss,
    fun _ m k eq e => Nat.find_min' live ⟨m,k,eq,e⟩,
    fun _ _ eq le => line_increment hp hq hc base eq le⟩

theorem line_reachable (P : ℕ → ℕ → ℕ → Prop) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) (h : ℕ)
    (live : ∃ n m k, p*n = q*m+h ∧ P n m k)
    (step : ∀ n m k, P n m k → ∃ j, P (n+q) (m+p) j) :
    ∃ n₀ m₀ k₀, p*n₀ = q*m₀+h ∧ P n₀ m₀ k₀ ∧
      (∀ L, ∃ j, P (n₀+q*L) (m₀+p*L) j) ∧
      ∀ n m, p*n = q*m+h → ((∃ k, P n m k) ↔ n₀ ≤ n) := by
  obtain ⟨n₀,m₀,k₀,base,poss,least,after⟩ := first_seed P hp hq hc h live
  have shifts (L : ℕ) : ∃ j, P (n₀+q*L) (m₀+p*L) j := by
    induction L with
    | zero => simpa using (show ∃ j, P n₀ m₀ j from ⟨k₀,poss⟩)
    | succ L ih =>
      obtain ⟨j,e⟩ := ih
      rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
      exact step _ _ _ e
  refine ⟨n₀,m₀,k₀,base,poss,shifts,fun n m eq => ⟨?_,?_⟩⟩
  · rintro ⟨k,e⟩
    exact least n m k eq e
  intro le
  obtain ⟨L,rfl,rfl⟩ := after n m eq le
  exact shifts L

theorem bounded_seeds_full (P : ℕ → ℕ → ℕ → Prop) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D → (∃ k, P n m k) →
      ∃ n₀ m₀ k₀ L : ℕ, P n₀ m₀ k₀ ∧ n₀ ≤ M ∧ m₀ ≤ M ∧ k₀ ≤ M ∧
        n = n₀+q*L ∧ m = m₀+p*L := by
  classical
  have single (h : Fin (D+1)) : ∃ B : ℕ,
      ∀ n m k, p*n = q*m+h.val → P n m k →
        ∃ n₀ m₀ k₀ L : ℕ, P n₀ m₀ k₀ ∧ n₀ ≤ B ∧ m₀ ≤ B ∧ k₀ ≤ B ∧
          n = n₀+q*L ∧ m = m₀+p*L := by
    by_cases live : ∃ n m k, p*n = q*m+h.val ∧ P n m k
    · obtain ⟨n₀,m₀,k₀,_,poss,least,after⟩ := first_seed P hp hq hc h.val live
      refine ⟨n₀+m₀+k₀,fun n m k eq e => ?_⟩
      obtain ⟨L,a,b⟩ := after n m eq (least n m k eq e)
      exact ⟨n₀,m₀,k₀,L,poss,by omega,by omega,by omega,a,b⟩
    exact ⟨0,fun n m k eq e => (live ⟨n,m,k,eq,e⟩).elim⟩
  choose B hB using single
  refine ⟨(∑ h, B h)+1,Nat.succ_pos _,?_⟩
  rintro n m lo hi ⟨k,e⟩
  let h : Fin (D+1) := ⟨p*n-q*m,by omega⟩
  have eq : p*n = q*m+h.val := (Nat.add_sub_of_le lo).symm
  obtain ⟨n₀,m₀,k₀,L,poss,a,b,c,d,f⟩ := hB h n m k eq e
  have cap : B h ≤ (∑ t, B t)+1 :=
    (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)).trans
      (Nat.le_succ _)
  exact ⟨n₀,m₀,k₀,L,poss,a.trans cap,b.trans cap,c.trans cap,d,f⟩

theorem bounded_seeds (P : ℕ → ℕ → ℕ → Prop) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D → (∃ k, P n m k) →
      ∃ n₀ m₀ k₀ L : ℕ, P n₀ m₀ k₀ ∧ k₀ ≤ M ∧ n = n₀+q*L ∧ m = m₀+p*L := by
  obtain ⟨M,pos,all⟩ := bounded_seeds_full P hp hq hc D
  refine ⟨M,pos,fun n m lo hi e => ?_⟩
  obtain ⟨n₀,m₀,k₀,L,poss,_,_,c,a,b⟩ := all n m lo hi e
  exact ⟨n₀,m₀,k₀,L,poss,c,a,b⟩

end LieMemory
