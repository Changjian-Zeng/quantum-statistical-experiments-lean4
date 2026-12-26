import SlopeMoment

noncomputable section
namespace FlagSlopes.Labels
open Real Matrix QuantumFlags
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

variable (p : Labels X Y U V)

def coordinate (j : p.J) := log (p.b j/p.a j)

theorem pair (j : p.J) : p.b j = p.a j * exp (p.coordinate j) := by
  rw [coordinate,exp_log (div_pos (p.hb j) (p.ha j)),mul_div_cancel₀ _ (p.ha j).ne']

def mass (s : ℝ) := ∑ j, p.a j*exp (s*p.coordinate j)
def weight (s : ℝ) (j : p.J) := p.a j*exp (s*p.coordinate j)/p.mass s

theorem mass_pos (s : ℝ) : 0 < p.mass s := by
  have ne : (Finset.univ : Finset p.J).Nonempty := by
    by_contra h
    have k := p.ma
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at k
    exact zero_ne_one k
  exact Finset.sum_pos (fun j _ => mul_pos (p.ha j) (exp_pos _)) ne

theorem weight_pos (s : ℝ) (j : p.J) : 0 < p.weight s j :=
  div_pos (mul_pos (p.ha j) (exp_pos _)) (p.mass_pos s)

theorem weight_sum (s : ℝ) : ∑ j, p.weight s j = 1 := by
  simp only [weight,← Finset.sum_div]
  exact div_self (p.mass_pos s).ne'

theorem left_weight (j : p.J) : p.weight 0 j = p.a j := by
  simp [weight,mass,p.ma]

theorem right_weight (j : p.J) : p.weight 1 j = p.b j := by
  simp [weight,mass,← p.pair,p.mb]

theorem left_transfer (s : ℝ) (j k : p.J) :
    exp (s*(p.coordinate k - p.coordinate j)) * p.weight s j =
      p.weight s k/p.a k * p.a j := by
  have a := (p.ha k).ne'
  rw [weight,weight,mul_sub,exp_sub]
  field_simp

theorem right_transfer (s : ℝ) (j k : p.J) :
    exp ((s-1)*(p.coordinate k - p.coordinate j)) * p.weight s j =
      p.weight s k/p.b k * p.b j := by
  have a := (p.ha k).ne'
  rw [p.pair k,p.pair j,weight,weight,sub_mul,mul_sub,one_mul,exp_sub,exp_sub,exp_sub]
  field_simp

def move (z : p.J × p.J × p.R) := p.coordinate z.2.1 - p.coordinate z.1

def operator (s : ℝ) (z : p.J × p.J × p.R) :=
  √(p.weight s z.1) • p.K z.1 z.2.1 z.2.2

theorem operator_tp (s : ℝ) : ∑ z, (p.operator s z)ᴴ * p.operator s z = 1 := by
  simp only [operator,Fintype.sum_prod_type,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt (p.weight_pos _ _).le,
    ← Finset.smul_sum,p.tp,← Finset.sum_smul,p.weight_sum,one_smul]

def instrument (s : ℝ) : Instrument I O :=
  ⟨p.J × p.J × p.R,p.move,p.operator s,p.operator_tp s⟩

theorem branch (s : ℝ) (Z : Matrix I I ℂ) (j k : p.J) (r : p.R) :
    (p.instrument s).branch Z (j,k,r) = p.weight s j • (p.K j k r * Z * (p.K j k r)ᴴ) := by
  simp only [Instrument.branch,instrument,operator,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt (p.weight_pos _ _).le]

end FlagSlopes.Labels

