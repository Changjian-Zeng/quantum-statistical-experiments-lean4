import PermutationTest
noncomputable section
namespace SpectralPairs
open Filter Matrix

def firstForm (a b c t r : ℂ) := a+b*t+c*t*r
def nextForm (a b c t r : ℂ) := (a+b-1)+(a+c-1)*r+(b+c-1)*t*r
def lastForm (a b c : ℂ) := a+b+c-2
def lineGap (a b c t r q : ℂ) :=
  discr ((1+q)^2) q (firstForm a b c t r) (t*nextForm a b c t r)
    (t^2*r*lastForm a b c)

theorem GeometricSum.line {t r q : ℕ → ℂ} (ht : GeometricSum t) (hr : GeometricSum r)
    (hq : GeometricSum q) (a b c : ℂ) : GeometricSum (fun j => lineGap a b c (t j) (r j) (q j)) := by
  have x := ((GeometricSum.const 1).add hq).pow 2
  have T := ((GeometricSum.const a).add ((GeometricSum.const b).mul ht)).add
    (((GeometricSum.const c).mul ht).mul hr)
  have S := ht.mul (((GeometricSum.const (a+b-1)).add ((GeometricSum.const (a+c-1)).mul hr)).add
    (((GeometricSum.const (b+c-1)).mul ht).mul hr))
  have D := (((ht.pow 2).mul hr).mul (.const (lastForm a b c)))
  have sd := (T.mul S).mul D
  have z := (GeometricSum.const 3).mul (D.pow 2)
  exact ((((hq.pow 3).mul (((T.mul S).sub D).pow 2)).add
    ((x.mul (hq.pow 2)).mul (((sd.sub ((T.pow 3).mul D)).sub (S.pow 3)).sub z))).add
    (((x.pow 2).mul hq).mul (sd.add z))).sub ((x.pow 3).mul (D.pow 2))

theorem opposite_line (a b c t r q : ℂ) (ht : t ≠ 0) (hr : r ≠ 0) (hq : q ≠ 0)
    (h : lineGap a b c t⁻¹ r⁻¹ q⁻¹ = 0) : lineGap c b a r t q = 0 := by
  have x : q^2*(1+q⁻¹)^2 = (1+q)^2 := by field_simp; ring
  have y : q^2*q⁻¹ = q := by field_simp
  have T : t*r*firstForm a b c t⁻¹ r⁻¹ = firstForm c b a r t := by
    unfold firstForm; field_simp; ring
  have S : (t*r)^2*(t⁻¹*nextForm a b c t⁻¹ r⁻¹) = r*nextForm c b a r t := by
    unfold nextForm; field_simp; ring
  have D : (t*r)^3*((t⁻¹)^2*r⁻¹*lastForm a b c) = r^2*t*lastForm c b a := by
    unfold lastForm; field_simp; ring
  unfold lineGap at *
  have m := discr_scale ((1+q⁻¹)^2) q⁻¹ (firstForm a b c t⁻¹ r⁻¹)
    (t⁻¹*nextForm a b c t⁻¹ r⁻¹) ((t⁻¹)^2*r⁻¹*lastForm a b c) q (t*r/q)
  rw [h, mul_zero, mul_div_cancel₀ _ hq, x, y, T, S, D] at m
  exact m

def ZeroLine (a b c : ℂ) (t r q : ℝ) :=
  ∀ j : ℕ, lineGap a b c ((t:ℂ)^j) ((r:ℂ)^j) ((q:ℂ)^j) = 0

theorem ZeroLine.reverse {a b c : ℂ} {t r q : ℝ} (h : ZeroLine a b c t r q)
    (ht : 0 < t) (hr : 0 < r) (hq : 0 < q) : ZeroLine c b a r t q := by
  intro j
  have nz {v : ℝ} (hv : 0 < v) := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hv.ne')
  apply opposite_line _ _ _ _ _ _ (nz ht) (nz hr) (nz hq)
  let W (v : ℝ) (i : ℕ) := (v:ℂ)^i * ((v:ℂ)^j)⁻¹
  have P {v : ℝ} (hv : 0 < v) : GeometricSum (W v) :=
    (GeometricSum.power hv).mul (.const _)
  have Q := (P ht).line (P hr) (P hq) a b c
  by_contra ne
  have ne' : lineGap a b c (W t 0) (W r 0) (W q 0) ≠ 0 := by simpa [W] using ne
  obtain ⟨i,hi,he⟩ := ((eventually_ge_atTop j).and (Q.eventual (j := 0) ne')).exists
  have f {v : ℝ} (hv : 0 < v) : W v i = (v:ℂ)^(i-j) := by
    rw [pow_sub₀ _ (Complex.ofReal_ne_zero.mpr hv.ne') hi]
  apply he
  rw [f ht, f hr, f hq, h]

end SpectralPairs
