import ControlCombination
import HarmonicControl

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder

theorem physical_allowance (B M : ℝ) (d : ℕ) {g η C : ℝ}
    (hg : 0 < g) (hp : 0 < η) (hb : 0 ≤ B) (hm : 0 ≤ M) :
    ∃ h > 0, ∀ᶠ n : ℕ in atTop, ∀ F : WordFold d n,
      B*(M*F.size*exp (-(C+η)*n)+exp (-(C+g/16)*n)) ≤ exp (-(C+h)*n) := by
  let u := min η (g/16)
  have hu : 0 < u := lt_min hp (by positivity)
  have eu : u ≤ η := min_le_left _ _
  have gu : u ≤ g/16 := min_le_right _ _
  refine ⟨u/2,by positivity,?_⟩
  filter_upwards [absorb_power (2*B*M) (d^2) (show C+u/2 < C+η by linarith),
    absorb_power (2*B) 0 (show C+u/2 < C+g/16 by linarith)] with n p q F
  have sz : (F.size:ℝ) ≤ ((n:ℝ)+1)^(d^2) := by exact_mod_cast F.bound
  have a := mul_le_mul_of_nonneg_right sz
    (show 0 ≤ 2*B*M*exp (-(C+η)*n) by positivity)
  simp only [pow_zero,mul_one] at q
  linarith only [a,p,q]

variable {I : Type} [Fintype I] [LinearOrder I] {d n : ℕ}
  {X : I → Mat (Fin d)} {C g η K : ℝ}

def MixedBound (X : I → Mat (Fin d)) (C g η K : ℝ) (n : ℕ) : Prop :=
  ∃ F : WordFold d n, HasMoment F ∧ ∀ w : I → ℝ, prior w →
    ∃ q H : ℝ, 0 ≤ q ∧
      q^4 ≤ ((Fintype.card I:ℝ)+Fintype.card (Edge I))^4 * (F.size * exp (-g*n)) ∧
      H ≤ ((Fintype.card I:ℝ)*F.size)^2 * exp (-C*n) ∧
      (q < 1/4 →
        let b := (Fintype.card (Edge I):ℝ)+1
        |optimum (weighted w) (error (foldedRows F X)) - pairSum (foldedRows F X) w| ≤
          17*q*H + (1+16*q)*b*exp (-(C-K*η)*n)*q^2/2 +
          b*((Fintype.card I:ℝ)*F.size*exp (-(C+η)*n)+exp (-(C+g/16)*n)))

theorem mixed_precision (hg : 0 < g) (hη : 0 < η) (small : 16*K*η < g)
    (p : ∀ᶠ n : ℕ in atTop, MixedBound X C g η K n) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, additive (copies X n) (exp (-(C+r)*n)) := by
  let m := (Fintype.card I:ℝ)
  let b := (Fintype.card (Edge I):ℝ)
  let L := max ((m+b)^4) (m^2)
  have pm : 0 ≤ m := Nat.cast_nonneg _
  have pb : 0 ≤ b+1 := by unfold b; positivity
  obtain ⟨h,hh,phys⟩ := physical_allowance (C := C) (b+1) m d hg hη pb pm
  obtain ⟨r,hr,ctl⟩ := control_combination L (b+1) (d^2*2) C (K*η) hg hh
    (by rw [← mul_assoc]; exact small.le) pb
  have tiny := (tail_vanishes 1 0 (show 0 < g/8 by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  refine ⟨r,hr,?_⟩
  filter_upwards [p,phys,ctl,tiny,control_deviation L (d^2*2) hg] with n u s t a z w hw
  obtain ⟨F,_,e⟩ := u
  obtain ⟨q,H,hq,q4,bh,main⟩ := e w hw
  have sz : (F.size:ℝ) ≤ ((n:ℝ)+1)^(d^2) := by exact_mod_cast F.bound
  have sz2 : (F.size:ℝ) ≤ ((n:ℝ)+1)^(d^2*2) := sz.trans
    (pow_le_pow_right₀ (by simp) (by omega))
  have q4' : q^4 ≤ L*((n:ℝ)+1)^(d^2*2)*exp (-g*n) := by
    rw [← mul_assoc] at q4
    exact q4.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) sz2 (Nat.cast_nonneg _) (le_trans (by positivity) (le_max_right _ _)))
      (exp_pos _).le)
  have bh' : H ≤ L*((n:ℝ)+1)^(d^2*2)*exp (-C*n) := by
    rw [mul_pow] at bh
    rw [pow_mul]
    exact bh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (Nat.cast_nonneg _) sz 2)
        (sq_nonneg _) (le_trans (by positivity) (le_max_right _ _))) (exp_pos _).le)
  simp only [pow_zero,mul_one,one_mul] at a
  have lt := (z q q4').trans_lt a
  obtain ⟨_,_,_,eq,eq'⟩ := folded_decisions F X
  rw [eq,eq']
  exact (main lt).trans ((add_le_add le_rfl (s F)).trans (t q H hq q4' bh'))

end MultipleDecisions