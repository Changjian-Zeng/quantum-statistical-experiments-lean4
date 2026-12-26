import AnglePlan

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

theorem sum_mark {σ : Finset Disk} {x : Disk} (h : x ∈ σ) :
    ∑ y : σ, mark x y = 1 := by
  rw [Finset.sum_eq_single (⟨x,h⟩ : σ)]
  · simp [mark]
  · intro y _ n
    exact ite_eq_right (fun p => n (Subtype.ext p.symm))
  simp

omit [Fintype I] [DecidableEq I] [DecidableEq O] in
theorem scale_gram (A : Matrix O I ℂ) {t : ℝ} (p : 0 ≤ t) :
    (√t • A)ᴴ * (√t • A) = t • (Aᴴ*A) := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt p]

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem scale_read (A : Matrix O I ℂ) (X : Matrix I I ℂ) {t : ℝ} (p : 0 ≤ t) :
    (√t • A) * X * (√t • A)ᴴ = t • (A*X*Aᴴ) := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt p]

namespace Plan
variable (p : Plan X Y S T s C)

abbrev Choices := (i : p.J) → (p.u i).R → (p.u i).D → Matrix (Bool × O) (I × Bool) ℂ

abbrev Outcomes := Σ i : p.J, (p.u i).R × (p.u i).D

def prob (x : p.σ) (i : p.J) := p.w i * mark (p.u i).src x / weight p.u p.w x

theorem prob_pos (x : p.σ) (i : p.J) : 0 ≤ p.prob x i :=
  div_nonneg (mul_nonneg (p.nonneg i) (mark_pos _ _)) (p.pos _ x.property).le

theorem prob_sum (x : p.σ) : ∑ i, p.prob x i = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (p.pos _ x.property).ne'

def part (x y : p.σ) (z : p.Outcomes) :=
  p.prob x z.1 * mark ((p.u z.1).dst z.2.1) y

theorem part_pos (x y : p.σ) (z : p.Outcomes) : 0 ≤ p.part x y z :=
  mul_nonneg (p.prob_pos _ _) (mark_pos _ _)

def instrument (K : p.Choices) (x y : p.σ) (z : p.Outcomes) :=
  √(p.part x y z) • K z.1 z.2.1 z.2.2

def count (z : p.Outcomes) := (p.u z.1).move z.2.1

theorem gram (K : p.Choices) (x : p.σ) (z : p.Outcomes) :
    ∑ y, (p.instrument K x y z)ᴴ * p.instrument K x y z =
      p.prob x z.1 • ((K z.1 z.2.1 z.2.2)ᴴ * K z.1 z.2.1 z.2.2) := by
  simp only [instrument,scale_gram _ (p.part_pos _ _ _)]
  rw [← Finset.sum_smul]
  unfold part
  rw [← Finset.mul_sum,sum_mark ((p.livesAt z.1).2 z.2.1),mul_one]

theorem preserves (K : p.Choices) (t : ∀ i, ∑ r, ∑ d, (K i r d)ᴴ*K i r d = 1)
    (x : p.σ) : ∑ y, ∑ z, (p.instrument K x y z)ᴴ * p.instrument K x y z = 1 := by
  rw [Finset.sum_comm]
  simp only [p.gram,Fintype.sum_sigma,Fintype.sum_prod_type,← Finset.smul_sum,t]
  rw [← Finset.sum_smul,p.prob_sum,one_smul]

theorem branch_sum (K : p.Choices) (W : Disk → Matrix (I × Bool) (I × Bool) ℂ)
    (r : ℝ) (y : p.σ) (z : p.Outcomes) :
    (∑ x : p.σ, weight p.u p.w x • exp (r*p.count z) •
      (p.instrument K x y z * W x * (p.instrument K x y z)ᴴ)) =
      p.w z.1 • (mark ((p.u z.1).dst z.2.1) y * exp (r*p.count z)) •
        (K z.1 z.2.1 z.2.2 * W (p.u z.1).src * (K z.1 z.2.1 z.2.2)ᴴ) := by
  have h := (p.livesAt z.1).1
  simp only [instrument,scale_read _ _ (p.part_pos _ _ _)]
  rw [Finset.sum_eq_single (⟨(p.u z.1).src,h⟩ : p.σ)]
  · simp only [part,prob,mark,ite_true,mul_one,
      smul_smul]
    congr 1
    field_simp [(p.pos _ h).ne']
  · intro x _ n
    have z₀ : mark (p.u z.1).src x = 0 := ite_eq_right (fun e => n (Subtype.ext e.symm))
    simp only [part,prob,z₀,mul_zero,zero_div,
      zero_mul,zero_smul,smul_zero]
  simp

end Plan
end AngleExtension
