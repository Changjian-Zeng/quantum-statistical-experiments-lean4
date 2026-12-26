import AngleTurning
import Mathlib
noncomputable section
namespace AngleShift
open Real Filter AngleContact AngleSaddle AngleTurning
open scoped Topology
set_option maxHeartbeats 1700000

variable {ι : Type*} {l : Filter ι} {C S R a : ℝ}
  {c s r y H t : ι → ℝ}

def arg (c s r y H t : ℝ) := H * t * B c s r * (Y c s r - y)

def part (t : ℝ) := (1 - exp (-t)) / t

theorem step_limit (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n) :
    Tendsto (fun n => part (t n)) l (𝓝 1) := by
  have h : HasDerivAt (fun u : ℝ => exp (-u)) (-1) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp)
  have h' := (hasDerivAt_iff_tendsto_slope).mp h
  have h0 : Tendsto t l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,hp.mono fun n hn => hn.ne'⟩
  have k := (h'.comp h0).neg
  rw [neg_neg] at k
  refine k.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,slope_def_field,sub_zero,neg_zero,exp_zero,part]
  ring

theorem identities {c s r y H t : ℝ} (e : Interior c s r) (ht : 0 < t)
    (eq : H*q c s r*t^3 = 1) :
    let u := exp (-t)
    let w := r*u
    let b := B c s w / B c s r
    let z := arg c s r y H t - part t ^ 2 / u
    y = Y c s r - k c s r * t^2 * arg c s r y H t ∧
    H * d₁ c s (X r) y w * t = b*z ∧
    H * d₂ c s y w * t^2 = b*part t*(1+u)/u +
      (P c s w + Q c s w) * t * z / B c s r ∧
    H * d₃ c s y w * t^3 = d₃ c s y w / q c s r ∧
    H * t^4 = t / q c s r := by
  let u := exp (-t)
  have hu : 0 < u := exp_pos _
  have h1 : u < 1 := shift_lt ht
  have b := B_pos e
  have p := q_pos e
  have qeq : q c s r = k c s r * B c s r := rfl
  have j : H*k c s r*B c s r*t^3 = 1 := by rw [qeq] at eq; linarith only [eq]
  have d : H*t*B c s r * drop (k c s r) u = part t ^ 2 / u := by
    rw [drop, show part t = (1-u)/t from rfl]
    field_simp
    linear_combination j
  have z : arg c s r y H t - part t ^ 2 / u =
      H*t*B c s r*(Y c s r-y-drop (k c s r) u) := by
    rw [← d,arg,mul_sub (H*t*B c s r) (Y c s r-y)]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold arg
    linear_combination (Y c s r-y) * j
  · rw [z, moved_first e hu h1]
    field_simp
    simp only [u]
    ring
  · rw [z,moved_second e hu h1,D]
    have g : H*(k c s r*B c s (r*u)*(1-u^2)/u)*t^2 =
        B c s (r*u) / B c s r * part t * (1+u)/u := by
      rw [show part t = (1-u)/t from rfl]
      field_simp
      linear_combination B c s (r*u)*(1-u^2) * j
    rw [mul_add,add_mul,g]
    congr 1
    field_simp
    simp only [u]
    ring
  · rw [eq_div_iff p.ne']
    linear_combination d₃ c s y (r * exp (-t)) * eq
  · rw [eq_div_iff p.ne']
    linear_combination t * eq

end AngleShift

