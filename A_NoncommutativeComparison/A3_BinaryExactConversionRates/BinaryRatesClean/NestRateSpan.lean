import NestRatePanel

noncomputable section
namespace NestOrder
open scoped ENNReal
open Set
set_option maxHeartbeats 1400000
variable {M : Type*} [AddCommMonoid M]

variable {P : Law M} {x y u : M} {m n : ℕ}

def span (P : Law M) (x y : M) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (m : ℕ) (_ : P (n•x) (m•y)), ENNReal.ofReal ((m:ℝ)/n)

theorem ratio (hn : 0 < n) (e : P (n•x) (m•y)) :
    ENNReal.ofReal ((m:ℝ)/n) ≤ span P x y :=
  le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le m (le_iSup_of_le e le_rfl)))

theorem upper {r : ℝ} (hr : 0 ≤ r) :
    span P x y ≤ ENNReal.ofReal r ↔
      ∀ n : ℕ, 0 < n → ∀ m : ℕ, P (n•x) (m•y) → (m:ℝ) ≤ r*n := by
  simp only [span,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff hr]
  exact forall_congr' (fun n => forall_congr' fun p => forall_congr' fun _ =>
    forall_congr' fun _ => div_le_iff₀ (Nat.cast_pos.mpr p))

theorem large {s : ℝ} (l : span P x y < ENNReal.ofReal s) :
    ∃ r : ℝ, 0 ≤ r ∧ r < s ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, P (n•x) (m•y) → (m:ℝ) ≤ r*n := by
  have h := (l.trans ENNReal.ofReal_lt_top).ne
  have e := ENNReal.ofReal_toReal h
  exact ⟨_,ENNReal.toReal_nonneg,lt_of_not_ge (fun t =>
    l.not_ge ((ENNReal.ofReal_le_ofReal t).trans_eq e)),(upper ENNReal.toReal_nonneg).mp e.ge⟩

theorem Process.reuse (p : Process P) {z : M} (e : P (x+z) (y+z)) (k : ℕ) :
    P (k•x+z) (k•y+z) := by
  induction k with
  | zero => simp only [zero_smul,zero_add]; exact p.refl _
  | succ k ih =>
    rw [succ_nsmul,succ_nsmul,add_assoc,add_assoc]
    apply p.trans (p.join (p.refl _) e)
    rw [add_left_comm,add_left_comm (k•y) y]
    exact p.join (p.refl _) ih

theorem Process.many (p : Process P) (e : P x y) (k : ℕ) : P (k•x) (k•y) := by
  simpa using p.reuse (z:=0) (by simpa using e : P (x+0) (y+0)) k

theorem Process.actual (p : Process P) (supply : ∀ z, ∃ c : ℕ, P (c•x) z)
    (hn : 0 < n) (h : stable P (n•x) (m•y)) :
    ENNReal.ofReal ((m:ℝ)/n) ≤ span P x y := by
  obtain ⟨z,g⟩ := h
  obtain ⟨c,f⟩ := supply z
  by_contra! lt
  obtain ⟨r,q,l,b⟩ := large lt
  have hn' : 0 < (n:ℝ) := by positivity
  have v := sub_pos.mpr ((lt_div_iff₀ hn').mp l)
  obtain ⟨k,t⟩ := exists_nat_gt (r*c/((m:ℝ)-r*n))
  have kp : 0 < k := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 ≤ r*c/((m:ℝ)-r*n)).trans_lt t)
  have e := p.trans (p.join (p.refl _) f) (p.trans (p.reuse g k) (p.join (p.refl _) (p.drop z)))
  rw [add_zero,smul_smul,smul_smul,← add_smul] at e
  have b' := b _ (Nat.add_pos_left (Nat.mul_pos kp hn) _) _ e
  push_cast at b'
  nlinarith [(div_lt_iff₀ v).mp t]

theorem rational_between {r t : ℝ} (hr : 0 ≤ r) (lt : r < t) :
    ∃ n m : ℕ, 0 < n ∧ r*n < m ∧ (m:ℝ) < t*n := by
  obtain ⟨n,h⟩ := exists_nat_gt (1/(t-r))
  have p : 0 < (n:ℝ) := (by have := sub_pos.mpr lt; positivity : 0 < 1/(t-r)).trans h
  refine ⟨n,⌊r*n⌋₊+1,by exact_mod_cast p,?_,?_⟩
  · push_cast; exact Nat.lt_floor_add_one _
  · push_cast
    nlinarith [Nat.floor_le (mul_nonneg hr p.le),(div_lt_iff₀ (sub_pos.mpr lt)).mp h]

theorem Process.test (p : Process P) (b : ∀ z, ∃ n : ℕ, P (n•u) z)
    (src : ∃ n : ℕ, P (n•x) u) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ≤ span P x y ↔ ∀ k : Panel P u, t*k.val y ≤ k.val x := by
  obtain ⟨j,h⟩ := src
  have pos (k : Panel P u) : 0 < k.val x := by
    have e := k.property.2.2.2 _ _ h
    rw [k.property.1,read_many k.property] at e
    by_contra! q
    exact not_le.mpr one_pos (e.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) q))
  constructor
  · intro l k
    by_contra! g
    have w : 0 < k.val y := pos_of_mul_pos_right ((pos k).trans g) ht.le
    apply l.not_gt
    apply lt_of_le_of_lt ((upper (div_nonneg (pos k).le w.le)).mpr ?_)
      ((ENNReal.ofReal_lt_ofReal_iff ht).mpr ((div_lt_iff₀ w).mpr g))
    intro n _ m a
    have e := k.property.2.2.2 _ _ a
    rw [read_many k.property,read_many k.property] at e
    rw [div_mul_eq_mul_div,le_div_iff₀ w,mul_comm (k.val x)]
    exact e
  · intro all
    by_contra! lt
    obtain ⟨r,q,l,g⟩ := large lt
    obtain ⟨n,m,hn,a,c⟩ := rational_between q l
    have sup (z : M) : ∃ i : ℕ, P (i•x) z := by
      obtain ⟨i,f⟩ := b z
      exact ⟨i*j,p.trans (by rw [← smul_smul]; exact p.many h i) f⟩
    have bad : Avoids (stable P) (n•x) (m•y) := by
      intro i hi e
      rw [smul_smul,smul_smul] at e
      have u := p.actual sup (Nat.mul_pos hi hn) e
      have z := (upper q).mpr g
      have d := (div_le_iff₀ (by positivity : 0 < ((i*n:ℕ):ℝ))).mp
        ((ENNReal.ofReal_le_ofReal_iff q).mp (u.trans z))
      push_cast at d
      have v := mul_lt_mul_of_pos_left a (show 0 < (i:ℝ) by positivity)
      linarith
    obtain ⟨k,nk⟩ := p.separate b bad
    rw [read_many k.property,read_many k.property] at nk
    have yk : 0 < k.val y := pos_of_mul_pos_right
      ((mul_pos (by positivity : 0 < (n:ℝ)) (pos k)).trans_le nk) (Nat.cast_nonneg _)
    have v := mul_lt_mul_of_pos_right c yk
    have w := mul_le_mul_of_nonneg_left (all k) (Nat.cast_nonneg n)
    linarith

end NestOrder
#print axioms NestOrder.span
#print axioms NestOrder.ratio
#print axioms NestOrder.upper
#print axioms NestOrder.large
#print axioms NestOrder.Process.reuse
#print axioms NestOrder.Process.many
#print axioms NestOrder.Process.actual
#print axioms NestOrder.rational_between
#print axioms NestOrder.Process.test
