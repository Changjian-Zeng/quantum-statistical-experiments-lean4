import AcoTBase

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem large_prime_fraction {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (N : ℕ) : ∃ p q : ℕ, 0 < p ∧ p < q ∧ N < q ∧ q.Prime ∧ p.Coprime q ∧
      (p:ℝ) / q ∈ Ioo a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(b-a))
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max n (N+1))
  obtain ⟨hle,hN⟩ := max_le_iff.mp hq
  have hq' : (0:ℝ) < q := by exact_mod_cast hprime.pos
  have hlt : 1/(b-a) < (q:ℝ) := hn.trans_le (by exact_mod_cast hle)
  let p := ⌊a*q⌋₊ + 1
  have hp : a*q < (p:ℝ) := by simpa [p] using Nat.lt_floor_add_one (a*q)
  have hp' : (p:ℝ) < b*q := by
    have h₁ := (div_lt_iff₀ (by linarith : 0 < b-a)).mp hlt
    unfold p
    push_cast
    nlinarith [Nat.floor_le (mul_pos ha hq').le]
  have hpq : p < q := by
    have h : (p:ℝ) < q := hp'.trans (mul_lt_of_lt_one_left hq' hb)
    exact_mod_cast h
  have hpos : 0 < p := Nat.succ_pos _
  have hc : p.Coprime q := Nat.coprime_comm.mp
    (hprime.coprime_iff_not_dvd.mpr (fun h => hpq.not_ge (Nat.le_of_dvd hpos h)))
  exact ⟨p,q,hpos,hpq,hN,hprime,hc,(lt_div_iff₀ hq').mpr hp,(div_lt_iff₀ hq').mpr hp'⟩

theorem large_fraction_near {x : ℝ} {P : ℝ → Prop} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : ∀ᶠ y in 𝓝 x, P y) (N : ℕ) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ N < q ∧ p.Coprime q ∧ P (p/q) := by
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt ha hx.1)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hb hx.2)
  obtain ⟨p,q,hp,hpq,hq,_,hcop,h'⟩ := large_prime_fraction
    ((max_lt_iff.mp hc).2) (hc'.trans hd) ((lt_min_iff.mp hd').2) N
  exact ⟨p,q,hp,hpq,hq,hcop,hsub ⟨(max_lt_iff.mp hc).1.trans h'.1,h'.2.trans (lt_min_iff.mp hd').1⟩⟩

theorem log_ratio_pow {w : ℝ} (hw : 1 < w) (p q : ℕ) (hq : 0 < q) :
    Real.log (w^p) / Real.log (w^q) = (p:ℝ) / q := by
  have h := Real.log_pos hw
  rw [Real.log_pow,Real.log_pow]
  field_simp

theorem accept_pow {w : ℝ} (hw : 1 < w) (p q : ℕ) (hq : 0 < q) :
    Accept (w^q,w^p) := by
  refine ⟨(p:ℚ) / q,?_⟩
  simpa using (log_ratio_pow hw p q hq).symm

end ArithmeticCriticalObstruction

