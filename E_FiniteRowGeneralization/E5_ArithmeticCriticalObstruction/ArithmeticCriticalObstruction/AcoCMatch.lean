import AcoCWord

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem match_of_feasible (hq : 0 < q) (hp : p ≤ q) (hf : feasible p q n) (x : Word n) :
    ∃ y : Word n, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x ∧ (spots x).card ≤ free y := by
  let k := (spots x).card
  let i := k/q
  let a := ones x + p*i
  let b := tags x - q*i
  have hqk : q*i ≤ k := Nat.mul_div_le _ _
  have hpk := (Nat.mul_le_mul_right i hp).trans hqk
  obtain ⟨hx,hb,hb'⟩ := letter_counts x
  have ha : a ≤ n := (Nat.add_le_add_left hpk _).trans hx
  have hbn : b ≤ n := (Nat.sub_le _ _).trans (hb'.trans hx)
  obtain ⟨ha',hbb,hs⟩ := packed_counts ha hbn
  refine ⟨packed n a b,?_,?_⟩
  · have hbq : b + q*i = tags x := Nat.sub_add_cancel (hqk.trans hb)
    rw [weight_eq,weight_eq,ha',hbb,← hbq]
    unfold a
    push_cast
    have hq' : (q:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · have hh : 2*k ≤ n+(p+q)*i := hf k (spots_le x)
    rw [add_mul] at hh
    rw [free,hs]
    change k ≤ n-(b-a)
    unfold a b
    change ones x + k ≤ n at hx
    change tags x ≤ ones x + k at hb'
    omega

theorem word_arithmetic (hq : 0 < q) (hp : 0 < p) (hc : p.Coprime q)
    {k : ℕ} (x : Word n) (hx : weight ((p:ℝ)/q) x = (k:ℝ) * ((p:ℝ)/q)) :
    ∃ i ≤ k/q, ones x = p*i ∧ tags x + q*i = k := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  rw [weight_eq] at hx
  have he : q * ones x + p * tags x = p * k := by
    have hh : (q:ℝ) * ones x + p * tags x = p * k := by
      field_simp at hx
      linarith
    exact_mod_cast hh
  have hd : p ∣ q * ones x := (Nat.dvd_add_iff_left (dvd_mul_right p (tags x))).mpr
    (by rw [he]; exact dvd_mul_right p k)
  obtain ⟨i,hi⟩ := hc.dvd_of_dvd_mul_left hd
  have hk : tags x + q*i = k := by
    rw [hi] at he
    apply Nat.mul_left_cancel hp
    rw [← he]
    ring
  exact ⟨i,(Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega),hi,hk⟩

theorem feasible_of_witness (hq : 0 < q) (hp : 0 < p) (hc : p.Coprime q)
    (h : ∀ k ≤ n, ∃ x : Word n, weight ((p:ℝ)/q) x = (k:ℝ)*((p:ℝ)/q) ∧ k ≤ free x) :
    feasible p q n := by
  intro k hk
  obtain ⟨x,hx,hk'⟩ := h k hk
  obtain ⟨i,hi,ha,hb⟩ := word_arithmetic hq hp hc x hx
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left (p+q) hi) n)
  have ht := (letter_counts x).2.2
  have hs := free_add x
  rw [add_mul]
  omega

theorem feasible_of_match (hq : 0 < q) (hp : 0 < p) (hc : p.Coprime q)
    (h : ∀ x : Word n, ∃ y : Word n,
      weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x ∧ (spots x).card ≤ free y) :
    feasible p q n := by
  apply feasible_of_witness hq hp hc
  intro k hk
  obtain ⟨x,hx,hx'⟩ := h (packed n 0 k)
  obtain ⟨ha,hb,hs⟩ := packed_counts (Nat.zero_le n) hk
  rw [weight_eq _ (packed n 0 k),ha,hb,Nat.cast_zero,zero_add,mul_comm] at hx
  rw [hs,Nat.sub_zero] at hx'
  exact ⟨x,hx,hx'⟩

end ArithmeticCriticalObstruction
