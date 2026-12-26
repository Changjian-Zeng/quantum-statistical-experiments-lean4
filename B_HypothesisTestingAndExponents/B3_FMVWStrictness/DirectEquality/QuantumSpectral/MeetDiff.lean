import QuantumSpectral.DiskMeet

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius
variable {P Q R A Y X : Space d} {c s ε : ℝ} {f g : Space d → ℂ}

theorem MeetDecay.swap (e : MeetDecay P Q R c) : MeetDecay Q P R c :=
  ⟨e.qr,e.pr,e.rq,e.rp,e.smallQ,e.smallP,e.smallR,e.flip,e.rate⟩

def meetDiff (P Q : Space d) (f : Space d → ℂ) (n : ℕ) (Y : Space d) : ℂ :=
  ∑ k ∈ Finset.range n, (f ((P*Q)^k * (P*Y)) - f ((P*Q)^k * (P*(Q*Y))))

theorem meetDiff_poly (P Q : Space d) (hf : Poly f) (n : ℕ) :
    Poly (fun Y => meetDiff P Q f n Y) := by
  induction n with
  | zero => simp only [meetDiff,Finset.range_zero,Finset.sum_empty];exact Poly.const 0
  | succ n ih =>
    have a := (MatrixPoly.const P).mul (MatrixPoly.id (m := d))
    have b := (MatrixPoly.const P).mul ((MatrixPoly.const Q).mul (MatrixPoly.id (m := d)))
    have u := ((MatrixPoly.const ((P*Q)^n)).mul a).pull hf
    have v := ((MatrixPoly.const ((P*Q)^n)).mul b).pull hf
    unfold meetDiff at *
    simp only [Finset.sum_range_succ]
    exact ih.add (u.sub v)

theorem meetDiff_zero (P : Space d) (f : Space d → ℂ) (n : ℕ) (hy : Q*Y=Y) :
    meetDiff P Q f n Y = 0 := by simp [meetDiff,hy]

theorem meetDiff_fixed (Q : Space d) (f : Space d → ℂ) (n : ℕ) (hy : P*Y=Y) :
    meetDiff P Q f n Y = f Y - f ((P*Q)^n*Y) := by
  induction n with
  | zero => simp [meetDiff]
  | succ n ih =>
    unfold meetDiff at *
    rw [Finset.sum_range_succ,ih,hy,pow_succ,Matrix.mul_assoc,Matrix.mul_assoc]
    ring

theorem meetDiff_bound (e : MeetDecay P Q R c) (rh : Rᴴ=R) (ri : R*R=R)
    (hc : c ∈ Ioo (0:ℝ) 1) (hf : Poly f) (he : 0 ≤ ε)
    (hb : ∀ Z, ‖Z‖ ≤ 1 → ‖f Z‖ ≤ ε) (n : ℕ) (hy : ‖Y‖ ≤ 1) :
    ‖meetDiff P Q f n Y‖ ≤ 4*ε/(1-c) := by
  have term (k : ℕ) (Z : Space d) (hz : ‖Z‖ ≤ 1) :
      ‖f ((P*Q)^k * Z) - f (R*Z)‖ ≤ 2*ε*c^k := by
    have a : (P*Q)^k*R=R := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,Matrix.mul_assoc,Matrix.mul_assoc P Q,e.qr,e.pr,ih]
    have b : R*(P*Q)^k=R := by
      clear a
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,← Matrix.mul_assoc,ih,← Matrix.mul_assoc,e.rp,e.rq]
    exact meet_schwarz rh ri a b (e.rate k) hz (pow_pos hc.1 _)
      (pow_le_one₀ hc.1.le hc.2.le) hf hb
  have eq : ∑ k ∈ Finset.range n, 4*ε*c^k ≤ 4*ε/(1-c) := by
    rw [← Finset.mul_sum,le_div_iff₀ (sub_pos.mpr hc.2),mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hc.1.le _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans eq)
  intro k _
  have l := term k _ ((e.smallP Y).trans hy)
  have r := term k _ ((e.smallP _).trans ((e.smallQ Y).trans hy))
  rw [← Matrix.mul_assoc R,e.rp] at l
  rw [← Matrix.mul_assoc R,e.rp,← Matrix.mul_assoc R,e.rq] at r
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (R*Y)) _).trans ?_
  rw [norm_sub_rev (f (R*Y))]
  linarith only [l,r]

end QuantumSpectral
