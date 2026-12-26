import ShiftIdentity
noncomputable section
namespace AngleShift
open Real Filter AngleContact AngleSaddle AngleTurning
open scoped Topology
set_option maxHeartbeats 1700000

variable {ι : Type*} {l : Filter ι} {C S R a : ℝ}
  {c s r y H t : ι → ℝ}

theorem limits (base : Interior C S R) (e : ∀ᶠ n in l, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n)
    (eq : ∀ᶠ n in l, H n * q (c n) (s n) (r n) * t n ^ 3 = 1)
    (ha : Tendsto (fun n => arg (c n) (s n) (r n) (y n) (H n) (t n)) l (𝓝 a)) :
    Tendsto y l (𝓝 (Y C S R)) ∧
    Tendsto (fun n => H n * d₁ (c n) (s n) (X (r n)) (y n) (r n*exp (-(t n))) * t n) l (𝓝 (a-1)) ∧
    Tendsto (fun n => H n * d₂ (c n) (s n) (y n) (r n*exp (-(t n))) * t n^2) l (𝓝 2) ∧
    Tendsto (fun n => H n * d₃ (c n) (s n) (y n) (r n*exp (-(t n))) * t n^3) l (𝓝 (-2)) ∧
    Tendsto (fun n => H n * t n^4) l (𝓝 0) := by
  have hi := (e.and (hp.and eq)).mono fun n h => identities (y := y n) h.1 h.2.1 h.2.2
  have v : 1 + R^2 ≠ 0 := by positivity
  have hk := (hs.mul hc).mul (hr.div ((hr.pow 2).const_add 1) v)
  have hx := ((hs.sub (hc.mul hr)).pow 2).div ((hr.pow 2).const_add 1) v
  have hy : Tendsto y l (𝓝 (Y C S R)) := by
    have h := hx.sub ((hk.mul (ht.pow 2)).mul ha)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul,sub_zero] at h
    exact h.congr' (hi.mono fun _ g => g.1.symm)
  have hu := (Real.continuous_exp.tendsto _).comp ht.neg
  rw [neg_zero, exp_zero] at hu
  have hw := hr.mul hu
  rw [mul_one] at hw
  have d := mul_pos base.plus base.minus
  have hb := hr.div ((hc.add (hs.mul hr)).mul (hs.sub (hc.mul hr))) d.ne'
  have hb' := hw.div ((hc.add (hs.mul hw)).mul (hs.sub (hc.mul hw))) d.ne'
  have hq := hk.mul hb
  have hb0 := (B_pos base).ne'
  have hq0 := (q_pos base).ne'
  have b := hb'.div hb hb0
  change Tendsto _ _ (𝓝 (B C S R / B C S R)) at b
  rw [div_self hb0] at b
  have m := step_limit ht hp
  have z := ha.sub ((m.pow 2).div hu one_ne_zero)
  rw [one_pow,div_one] at z
  have f := (hs.mul hw).div (hc.add (hs.mul hw)) base.plus.ne'
  have g := (hc.mul hw).div (hs.sub (hc.mul hw)) base.minus.ne'
  have p := f.mul (f.const_sub 1)
  have j := g.mul (g.const_add 1)
  refine ⟨hy,?_,?_,?_,?_⟩
  · have w := b.mul z
    rw [one_mul] at w
    exact w.congr' (hi.mono fun _ i => i.2.1.symm)
  · have w := (((b.mul m).mul (hu.const_add 1)).div hu one_ne_zero).add
      ((((p.add j).mul ht).mul z).div hb hb0)
    norm_num at w
    exact w.congr' (hi.mono fun _ i => i.2.2.1.symm)
  · have w : Tendsto (fun n => d₃ (c n) (s n) (y n) (r n*exp (-(t n)))) l
        (𝓝 (d₃ C S (Y C S R) R)) :=
      (((hy.const_sub 1).mul p).mul ((f.const_mul 2).const_sub 1)).sub
        ((hy.mul j).mul ((g.const_mul 2).const_add 1))
    have u := w.div hq hq0
    change Tendsto _ _ (𝓝 (d₃ C S (Y C S R) R / q C S R)) at u
    rw [contact_cubic base, mul_div_cancel_right₀ _ hq0] at u
    exact u.congr' (hi.mono fun _ i => i.2.2.2.1.symm)
  · have w := ht.div hq hq0
    rw [zero_div] at w
    exact w.congr' (hi.mono fun _ i => i.2.2.2.2.symm)

end AngleShift

