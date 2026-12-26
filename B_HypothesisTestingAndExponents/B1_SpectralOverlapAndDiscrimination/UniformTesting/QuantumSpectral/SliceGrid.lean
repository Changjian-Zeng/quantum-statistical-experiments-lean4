import QuantumSpectral.SliceForward
import QuantumSpectral.LimitFormula
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

def meshLevel (c : ℝ) (n : ℕ) (a : ℝ) := c * (1 + a / ((n : ℝ)+1))

theorem mesh_identities (hc : 0 < c) (n : ℕ) :
    c < meshLevel c n 1 ∧ meshLevel c n 1 < meshLevel c n 2 ∧
    1 / (1-c/meshLevel c n 1) = (n:ℝ)+2 ∧
    1 / (1-meshLevel c n 1/meshLevel c n 2) = (n:ℝ)+3 := by
  unfold meshLevel
  refine ⟨?_,?_,?_,?_⟩
  · exact lt_mul_of_one_lt_right hc (lt_add_of_pos_right _ (by positivity))
  · gcongr
    norm_num
  · have h : 0 < c * (1 + 1 / ((n : ℝ)+1)) := by positivity
    apply (div_eq_iff (sub_pos.mpr ((div_lt_one h).mpr
      (lt_mul_of_one_lt_right hc (lt_add_of_pos_right _ (by positivity))))).ne').mpr
    field_simp
    ring
  · have h : 0 < c * (1 + 2 / ((n : ℝ)+1)) := by positivity
    have l : c * (1 + 1 / ((n : ℝ)+1)) < c * (1 + 2 / ((n : ℝ)+1)) := by
      gcongr
      norm_num
    apply (div_eq_iff (sub_pos.mpr ((div_lt_one h).mpr l)).ne').mpr
    field_simp
    ring

theorem mesh_upper (hc : 0 < c) (n : ℕ) :
    (meshLevel c n 2)^n ≤ Real.exp 2 * c^n := by
  rw [meshLevel,mul_pow,mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hc n).le
  refine (pow_le_pow_left₀ (by positivity) (show 1+2/((n:ℝ)+1) ≤
      Real.exp (2/((n:ℝ)+1)) by rw [add_comm]; exact Real.add_one_le_exp _) n).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem mesh_product (hc : 0 < c) {B C : ℝ} (hb : 0 < B)
    (n s : ℕ) (bound : C ≤ B*((n:ℝ)+1)^s) :
    (1+C/(1-meshLevel c n 1/meshLevel c n 2))*(meshLevel c n 2)^n ≤
      ((1+3*B)*Real.exp 2) * ((n:ℝ)+1)^(s+1)*c^n := by
  obtain ⟨h1,h2,_,e⟩ := mesh_identities hc n
  rw [show C/(1-meshLevel c n 1/meshLevel c n 2) = C*((n:ℝ)+3) by
    rw [← e,mul_one_div]]
  have hh := one_le_pow₀ (show (1 : ℝ) ≤ (n:ℝ)+1 by simp) (n := s+1)
  have hl : C*((n:ℝ)+3) ≤ B*((n:ℝ)+1)^s*(3*((n:ℝ)+1)) :=
    mul_le_mul bound (by linarith) (by positivity) (by positivity)
  have hs : 1 + C*((n:ℝ)+3) ≤ (1+3*B)*((n:ℝ)+1)^(s+1) := by
    rw [pow_succ] at hh ⊢
    nlinarith only [hl,hh]
  have hp := hc.trans (h1.trans h2)
  exact (mul_le_mul hs (mesh_upper hc n) (by positivity) (by positivity)).trans_eq (by ring)

end QuantumSpectral

#print axioms QuantumSpectral.meshLevel
#print axioms QuantumSpectral.mesh_identities
#print axioms QuantumSpectral.mesh_upper
#print axioms QuantumSpectral.mesh_product
