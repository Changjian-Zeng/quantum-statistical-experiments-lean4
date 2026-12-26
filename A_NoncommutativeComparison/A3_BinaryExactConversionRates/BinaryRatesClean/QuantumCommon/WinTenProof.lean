import QuantumCommon.WinTenCore

noncomputable section

namespace QuantumCommon.WinTen

set_option maxHeartbeats 800000

def Cubic.eval (s : Cubic) (x y : ℝ) :=
  s.a*x^3 + s.b*x^2*y + s.c*x*y^2 + s.d*y^3

theorem Cubic.eval_lt {s t : Cubic} (h : s.lt t = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1) :
    s.eval x y < t.eval x y := by
  simp only [Cubic.lt, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  have ha' : 0 < (t.a : ℝ) - s.a := sub_pos.mpr (by exact_mod_cast ha)
  have hb' : 0 < (t.b : ℝ) - s.b := sub_pos.mpr (by exact_mod_cast hb)
  have hc' : 0 < (t.c : ℝ) - s.c := sub_pos.mpr (by exact_mod_cast hc)
  have hd' : 0 < (t.d : ℝ) - s.d := sub_pos.mpr (by exact_mod_cast hd)
  rw [← sub_pos]
  have he : t.eval x y - s.eval x y =
      ((t.a : ℝ) - s.a)*x^3 + ((t.b : ℝ) - s.b)*x^2*y +
      ((t.c : ℝ) - s.c)*x*y^2 + ((t.d : ℝ) - s.d)*y^3 := by
    unfold Cubic.eval
    ring
  rw [he]
  rcases hx.eq_or_lt with hzero | hpos
  · have hy' : 0 < y := by linarith
    positivity
  · positivity

theorem Cubic.eval_plus (s t : Cubic) (x y : ℝ) :
    (s.plus t).eval x y = s.eval x y + t.eval x y := by
  simp only [Cubic.eval, Cubic.plus, Nat.cast_add]
  ring

theorem eval_triple (a b c d e f : ℕ) (x y : ℝ) :
    (triple a b c d e f).eval x y = (a*x + b*y)*(c*x + d*y)*(e*x + f*y) := by
  simp only [Cubic.eval, triple, Nat.cast_add, Nat.cast_mul]
  ring

theorem cast_geom (z j : ℕ) :
    (geom z j : ℝ) = 2000^j * binSum (z/2000 : ℝ) j := by
  induction j with
  | zero => simp [geom, binSum]
  | succ j ih =>
    rw [geom, binSum_step, pow_succ, div_pow]
    push_cast
    rw [ih]
    field_simp

def den (v : ℝ) := 8192 * (1 + v)

def alpha (t : Row) (x y u : ℝ) := u * ((t.c*x + t.e*y) / t.n - 32)

def beta (t : Row) (x y u : ℝ) := u * ((t.d*x + t.h*y) / t.n)

def factor (t : Row) (i j : ℕ) (u : ℝ) :=
  (mass t j : ℝ) * den (2^i*u) * den (16*(2^i*u))

theorem factor_pos {t : Row} (hn : 0 < t.n) (i j : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < factor t i j u := by
  unfold factor mass den
  positivity

theorem den_eq {t : Row} {x y u : ℝ} (hxy : x+y=1)
    (he : 8192*u = t.l*x + t.r*y) (p : ℝ) :
    (8192 + p*t.l)*x + (8192 + p*t.r)*y = den (p*u) := by
  unfold den
  linear_combination 8192*hxy - p*he

theorem line_eq {t : Row} (hn : 0 < t.n) (j : ℕ) (x y u : ℝ) :
    u * (((t.c:ℝ) * 2000^j + (t.d:ℝ) * geom t.z j)*x +
      ((t.e:ℝ) * 2000^j + (t.h:ℝ) * geom t.z j)*y) =
    (alpha t x y u + beta t x y u * binSum (t.z/2000 : ℝ) j + 32*u) *
      (mass t j : ℝ) := by
  have hn' : (t.n : ℝ) ≠ 0 := by positivity
  unfold alpha beta mass
  push_cast
  rw [cast_geom]
  field_simp
  ring

theorem eval_bound {t : Row} (hn : 0 < t.n) {x y u : ℝ} (hxy : x+y=1)
    (he : 8192*u = t.l*x + t.r*y) (i j : ℕ) :
    u * (bound t i j).eval x y =
      (alpha t x y u + beta t x y u * binSum (t.z/2000 : ℝ) j + 32*u) *
        factor t i j u := by
  unfold bound
  dsimp only
  rw [eval_triple]
  push_cast
  rw [den_eq hxy he, den_eq hxy he, mul_assoc 16 ((2:ℝ)^i) u]
  rw [← mul_assoc u, ← mul_assoc u, line_eq hn]
  simp only [factor, mul_assoc]

theorem aux_eq {v : ℝ} (hv : 0 < v) (u : ℝ) :
    (binG v + binG (16*v) + 32*u) * den v * den (16*v) =
    v*8192*(den (16*v) + 16*den v) + 32*u*den v*den (16*v) := by
  unfold binG den
  field_simp

theorem eval_actual {t : Row} {x y u : ℝ} (hu : 0 < u) (hxy : x+y=1)
    (he : 8192*u = t.l*x + t.r*y) (i j : ℕ) :
    u * (actual t i j).eval x y =
      (binG (2^i*u) + binG (16*(2^i*u)) + 32*u) * factor t i j u := by
  have hfix (v : ℝ) : v*x + v*y = v := by rw [← mul_add, hxy, mul_one]
  have hsplit (a b c d : ℝ) :
      (a+16*c)*x + (b+16*d)*y = a*x + b*y + 16*(c*x+d*y) := by ring
  unfold actual
  dsimp only
  rw [Cubic.eval_plus, eval_triple, eval_triple]
  push_cast
  rw [hsplit, den_eq hxy he, den_eq hxy he, mul_assoc 16 ((2:ℝ)^i) u]
  rw [hfix, hfix, hfix]
  unfold factor
  have h := aux_eq (v := 2^i*u) (by positivity) u
  linear_combination - (mass t j : ℝ) * h

theorem get_test {t : Row} {k i : ℕ} (h : tests t k = true) (hi : i < k) :
    test t i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tests, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hk | hk
    · exact hk.symm ▸ h.1
    · exact ih h.2 hk

theorem band {t : Row} (h : valid t = true)
    {x y u : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1)
    (he : 8192*u = t.l*x + t.r*y) :
    WinBand 10 (fun i => binG (2^i * u) + binG (16*(2^i * u))) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, hz⟩, hz'⟩, hn⟩, hd⟩, hh⟩, htest⟩
  refine ⟨t.z / 2000, alpha t x y u, beta t x y u, ?_, ?_, ?_, ?_⟩
  · have hz₁ : (1000:ℝ) ≤ t.z := by exact_mod_cast hz
    linarith
  · have hz₂ : (t.z:ℝ) ≤ 4000 := by exact_mod_cast hz'
    linarith
  · unfold beta
    rcases hx.eq_or_lt with hzero | hpos
    · have hy' : 0 < y := by linarith
      positivity
    · positivity
  · intro i hi
    have ht := get_test htest (i := i) (by omega)
    rw [test, Bool.and_eq_true] at ht
    have lo := mul_lt_mul_of_pos_left (Cubic.eval_lt ht.1 hx hy hxy) hu
    have up := mul_lt_mul_of_pos_left (Cubic.eval_lt ht.2 hx hy hxy) hu
    rw [eval_bound hn hxy he, eval_actual hu hxy he] at lo up
    exact ⟨lt_of_add_lt_add_right (lt_of_mul_lt_mul_right lo
      (factor_pos hn i i hu).le), lt_of_add_lt_add_right (lt_of_mul_lt_mul_right up
      (factor_pos hn i (i+1) hu).le)⟩

def Covers (l r : ℕ) : Prop :=
  ∀ {u : ℝ}, 0 < u → l ≤ 8192*u → 8192*u ≤ r →
    WinBand 10 (fun i => binG (2^i * u) + binG (16*(2^i * u)))

theorem Covers.join {l m r : ℕ} (a : Covers l m) (b : Covers m r) :
    Covers l r := by
  intro u hu hl hr
  rcases le_total (8192*u) (m:ℝ) with hm | hm
  · exact a hu hl hm
  · exact b hu hm hr

theorem covers {t : Row} (h : valid t = true) : Covers t.l t.r := by
  intro u hu hl hr
  have hlr : t.l < t.r := by
    have h' := h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.1.1.1.1.1
  have hpos : 0 < (t.r:ℝ) - t.l := sub_pos.mpr (by exact_mod_cast hlr)
  refine band h hu (div_nonneg (sub_nonneg.mpr hr) hpos.le)
    (div_nonneg (sub_nonneg.mpr hl) hpos.le) ?_ ?_
  · field_simp
    ring
  · field_simp
    ring

end QuantumCommon.WinTen
