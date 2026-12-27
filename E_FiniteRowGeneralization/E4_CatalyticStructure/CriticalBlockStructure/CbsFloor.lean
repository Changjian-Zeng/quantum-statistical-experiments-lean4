import CbsBase

namespace CriticalBlockStructure
open QuantumCommon

variable {F : ℕ → ℕ → Prop} {p q : ℕ}

/-- The two tests use three positive blocks. The second test needs
only one block, used twice if the experiment asks for a pair. -/
def TwoTests (F : ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ F (k*q) (k*p) ∧ F ((k+1)*q) ((k+1)*p)) ∧
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ F u v ∧ p*u = q*v+1

private theorem floor_nat (p q n : ℕ) :
    ⌊(p:ℝ) / q * n⌋₊ = p*n/q := by
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

private theorem unit_gap (hs : BlockStable F) (hp : 0 < p) (hq : 0 < q)
    (hc : Nat.Coprime p q) (h : EventuallyFloor F ((p:ℝ) / q)) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ F u v ∧ p*u = q*v+1 := by
  obtain ⟨N,hN⟩ := h
  rcases eq_or_lt_of_le (show 1 ≤ q from hq) with eq | gt
  · subst q
    have hf := hN (N+2) (by omega)
    rw [floor_nat, Nat.div_one] at hf
    have hh := Nat.le_mul_of_pos_left (N+2) hp
    refine ⟨N+2, p*(N+2)-1, by omega, by omega, hs.down hf (Nat.sub_le _ _), ?_⟩
    rw [Nat.one_mul]
    omega
  obtain ⟨r,_,hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc gt
  let u := r + (N+1)*q
  have hn : N < u := (Nat.le_mul_of_pos_right (N+1) hq).trans (Nat.le_add_left _ _)
  have he : p*u%q = 1 := by
    dsimp [u]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, hr]
  have hv : 0 < p*u/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.one_mul]
    exact (Nat.le_mul_of_pos_left q (Nat.succ_pos N)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left u hp))
  have hf := hN u hn.le
  rw [floor_nat] at hf
  exact ⟨u, p*u/q, by omega, hv, hf, by rw [← he, Nat.div_add_mod]⟩

private theorem split_floor (hq : 0 < q) (hc : Nat.Coprime p q)
    {u v : ℕ} (he : p*u = q*v+1) (N n : ℕ) (hn : N*q + u*q ≤ n) :
    ∃ k j : ℕ, N ≤ k ∧ k*q + u*j = n ∧ k*p + v*j = p*n/q := by
  let j := p*n%q
  have hj : j < q := Nat.mod_lt _ hq
  have hu : N*q + u*j ≤ n := (Nat.add_le_add_left (Nat.mul_le_mul_left u hj.le) _).trans hn
  have ht : p*(u*j) = q*(v*j) + j := by
    rw [← Nat.mul_assoc, he, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hx : p*n = q*(p*n/q)+j := (Nat.div_add_mod _ _).symm
  have hd : q ∣ n-u*j := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_sub, ht, hx, Nat.add_sub_add_right]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hd
  rw [Nat.mul_comm q k] at hk
  have hk' : k*q + u*j = n := by
    rw [← hk, Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hu)]
  refine ⟨k,j,Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right (hu.trans_eq hk'.symm)) hq,hk',?_⟩
  have hmul := congrArg (p * ·) hk'
  rw [Nat.mul_add, ht, ← Nat.add_assoc, Nat.mul_comm k q, Nat.mul_left_comm p q,
    Nat.mul_comm p k, ← Nat.mul_add] at hmul
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel (hmul.trans hx))

theorem floor_of_tests (hs : BlockStable F) (hq : 0 < q) (hc : Nat.Coprime p q)
    (t : TwoTests F p q) : EventuallyFloor F ((p:ℝ) / q) := by
  obtain ⟨⟨k,hk,h₁,h₂⟩,u,v,_,_,hf,he⟩ := t
  obtain ⟨N,hN⟩ := (proportional_blocks_iff_consecutive hs p q).mpr ⟨k,hk,h₁,h₂⟩
  refine ⟨N*q+u*q,fun n hn => ?_⟩
  obtain ⟨l,j,hl,ha,hb⟩ := split_floor hq hc he N n hn
  have h := hs.add (hN l hl) (repeat_block hs hf j)
  rw [ha,hb] at h
  rwa [floor_nat]

theorem floor_iff_tests (hs : BlockStable F) (hp : 0 < p) (hq : 0 < q)
    (hc : Nat.Coprime p q) :
    EventuallyFloor F ((p:ℝ) / q) ↔ TwoTests F p q := by
  refine ⟨fun h => ⟨?_,unit_gap hs hp hq hc h⟩,floor_of_tests hs hq hc⟩
  obtain ⟨n,hn,hf,hg⟩ := (eventual_ratio_iff_consecutive hs p hq).mp h
  exact ⟨n,hn,by simpa using hf 0 hq,hg⟩

end CriticalBlockStructure
