import AcoTBase

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem ratio_powers {u v : ℝ} (hu : 1 < u) (hv : 1 < v) {r : ℚ}
    (he : (r:ℝ) = Real.log v / Real.log u) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
      (p:ℝ) = (Real.log v / Real.log u) * q ∧ v^q = u^p := by
  have ha := Real.log_pos hu
  have hb := Real.log_pos hv
  have hr : 0 < r := by
    have h : (0:ℝ) < r := by rw [he]; exact div_pos hb ha
    exact_mod_cast h
  let p := r.num.natAbs
  have hp : (p:ℤ) = r.num := by
    unfold p
    have := Rat.num_pos.mpr hr
    omega
  have hq : (r:ℝ) * r.den = (r.num:ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
  have e : (p:ℝ) = (Real.log v / Real.log u) * r.den := by
    rw [← he,hq]
    exact_mod_cast hp
  refine ⟨p,r.den,Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne',r.den_pos,e,?_⟩
  apply Real.log_injOn_pos (show (0:ℝ) < v^r.den from pow_pos (zero_lt_one.trans hv) _)
    (show (0:ℝ) < u^p from pow_pos (zero_lt_one.trans hu) _)
  change Real.log (v^r.den) = Real.log (u^p)
  rw [Real.log_pow,Real.log_pow,e]
  field_simp

theorem log_five_irrational {u : ℝ} (h₂ : 2 < u) (h₃ : u < 3)
    (hu : ∃ a : ℚ, (a:ℝ)=u) : Irrational (Real.log 5 / Real.log u) := by
  obtain ⟨a,rfl⟩ := hu
  rintro ⟨r,hr⟩
  obtain ⟨p,q,hp,_,_,he⟩ := ratio_powers (u := (a:ℝ)) (v := 5) (by linarith) (by norm_num) hr
  have e : (5:ℚ)^q = a^p := by exact_mod_cast he
  have h := congrArg Rat.den e
  rw [Rat.den_pow,Rat.den_pow] at h
  have h' : a.den^p = 1 := by simpa using h.symm
  have hi := (Rat.den_eq_one_iff a).mp ((Nat.pow_eq_one.mp h').resolve_right hp.ne')
  have hx : (a.num:ℝ) = a := by exact_mod_cast hi
  rw [← hx] at h₂ h₃
  have h : (2:ℤ) < a.num := by exact_mod_cast h₂
  have h' : a.num < (3:ℤ) := by exact_mod_cast h₃
  omega

theorem accepted_denominator {a b : ℚ} (h : ((a:ℝ),(b:ℝ)) ∈ Omega)
    (hy : Accept ((a:ℝ),(b:ℝ))) :
    b.den ∣ a.den := by
  obtain ⟨r,hr⟩ := hy
  obtain ⟨ha,hb,_,hc⟩ := omega_bounds h
  obtain ⟨p,q,_,hq,he,he'⟩ := ratio_powers ha hb hr
  have hpq : p ≤ q := by
    have hle : (p:ℝ) ≤ q := by
      rw [he]
      apply mul_le_of_le_one_left (by positivity)
      linarith
    exact_mod_cast hle
  have hh : b^q = a^p := by exact_mod_cast he'
  have hd := congrArg Rat.den hh
  rw [Rat.den_pow,Rat.den_pow] at hd
  apply (Nat.pow_dvd_pow_iff hq.ne').mp
  rw [hd]
  exact pow_dvd_pow a.den hpq

theorem accepted_integer {a b : ℚ} (h : ((a:ℝ),(b:ℝ)) ∈ Omega)
    (hy : Accept ((a:ℝ),(b:ℝ))) :
    ∃ k : ℤ, (b:ℝ) * a.den = (k:ℝ) := by
  obtain ⟨n,hn⟩ := accepted_denominator h hy
  refine ⟨b.num * n,?_⟩
  have he : (b:ℝ) * b.den = (b.num:ℝ) := by exact_mod_cast Rat.mul_den_eq_num b
  rw [hn,Nat.cast_mul,← mul_assoc,he]
  push_cast
  rfl

end ArithmeticCriticalObstruction

