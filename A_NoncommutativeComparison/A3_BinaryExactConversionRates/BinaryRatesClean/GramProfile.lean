import GramLinear
import Mathlib.Analysis.Convex.Continuous

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X : Packet L}
    {T B : Sq X.D}

def profile (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) (T B : Sq X.D) (x : ℝ) :=
  max (envelope c g X (T+x • B)) (envelope c g X (T+(-x) • B))

theorem profile_convex (h : Ordinary c g)
    (hp : ∀ x ∈ Set.Ioo (-1:ℝ) 1, (T+x • B).PosSemidef) :
    ConvexOn ℝ (Set.Ioo (-1:ℝ) 1) (profile c g X T B) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb e
  simp only [smul_eq_mul,profile]
  have step (u v : ℝ) (hu : u ∈ Set.Ioo (-1:ℝ) 1) (hv : v ∈ Set.Ioo (-1:ℝ) 1) :
      envelope c g X (T+(a*u+b*v) • B) ≤
        a * envelope c g X (T+u • B) + b * envelope c g X (T+v • B) := by
    have eq : T + (a*u+b*v) • B = a • (T+u • B) + b • (T+v • B) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,e,
        one_smul,add_smul]
    rw [eq]
    exact (envelope_add h ((hp u hu).smul ha) ((hp v hv).smul hb)).trans_eq
      (congrArg₂ (· + ·) (envelope_scale h (hp u hu) ha) (envelope_scale h (hp v hv) hb))
  apply max_le
  · exact (step x y hx hy).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  · rw [neg_add,← mul_neg,← mul_neg]
    exact (step (-x) (-y) ⟨by linarith [hx.2],by linarith [hx.1]⟩
      ⟨by linarith [hy.2],by linarith [hy.1]⟩).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

theorem profile_continuous (h : Ordinary c g)
    (hp : ∀ x ∈ Set.Ioo (-1:ℝ) 1, (T+x • B).PosSemidef) :
    ContinuousOn (profile c g X T B) (Set.Ioo (-1:ℝ) 1) :=
  (profile_convex h hp).continuousOn isOpen_Ioo

theorem profile_rise (h : Ordinary c g)
    (hp : ∀ x ∈ Set.Ioo (-1:ℝ) 1, (T+x • B).PosSemidef)
    {x : ℝ} (hx : 0 < x) (hy : exp 1*x < 1) :
    exp 1 * profile c g X T B x - (exp 1 - 1)*envelope c g X T ≤
      profile c g X T B (exp 1*x) := by
  have p := exp_pos 1
  have t : 0 ≤ (exp 1 - 1) / exp 1 :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)) p.le
  have u : 0 ≤ (1:ℝ) / exp 1 := by positivity
  have e : (exp 1 - 1) / exp 1 + 1 / exp 1 = 1 := by field_simp; ring
  have a := (profile_convex h hp).2
    (show (0:ℝ) ∈ Set.Ioo (-1:ℝ) 1 from ⟨neg_one_lt_zero,one_pos⟩)
    (show exp 1*x ∈ Set.Ioo (-1:ℝ) 1 from ⟨neg_one_lt_zero.trans (mul_pos p hx),hy⟩) t u e
  simp only [smul_eq_mul,mul_zero,zero_add,one_div,inv_mul_cancel_left₀ p.ne'] at a
  have z : profile c g X T B 0 = envelope c g X T := by simp [profile]
  rw [z] at a
  field_simp at a
  linarith

end RayForms
#print axioms RayForms.profile
#print axioms RayForms.profile_convex
#print axioms RayForms.profile_continuous
#print axioms RayForms.profile_rise
