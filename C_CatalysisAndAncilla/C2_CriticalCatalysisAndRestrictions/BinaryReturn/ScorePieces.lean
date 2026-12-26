import ScoreSize
import ScoreReturn

noncomputable section
namespace FlagOrder
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def single (w : Point → ℝ) (u : Point → Bool → ℂ) (X : Matrix I I ℂ)
    (t : Trial I O) (r : t.R) : Both O :=
  fun g => w t.start • g (t.dest r) • (t.K r * input X u t.start * (t.K r)ᴴ)

def branch (X Y : Matrix I I ℂ) (t : Trial I O) (r : t.R) : Values O :=
  (single (fun _ => 1) Point.u X t r,single Point.ratio Point.v Y t r)

def rest (U V : Matrix O O ℂ) (z : Point) : Values O :=
  (fun g => g z • output U Point.u z,fun g => z.ratio • g z • output V Point.v z)

theorem expand (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (t : Trial I O) :
    test X Y U V t = (∑ r, branch X Y t r) - rest U V t.start := by
  apply Prod.ext <;> funext g <;>
    simp [test,changeRow,Prod.fst_sum,Prod.snd_sum,branch,single,rest,smul_sub,Finset.smul_sum]

variable (t : Trial I O) (s : Finset t.R) (a : t.R → ℝ)
  (p : ∀ i ∈ s, 0 ≤ a i) (m : ∑ i ∈ s, a i • ((t.K i)ᴴ * t.K i) = 1)

def reduce (p : ∀ i ∈ s, 0 ≤ a i) (m : ∑ i ∈ s, a i • ((t.K i)ᴴ * t.K i) = 1) :
    Trial I O where
  start := t.start
  R := s
  dest i := t.dest i
  K i := √(a i) • t.K i
  tp := by
    rw [← m,← s.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_self_sqrt (p i i.property)]

theorem shrink (X Y : Matrix I I ℂ) :
    ∑ r, branch X Y (reduce t s a p m) r = ∑ r ∈ s, a r • branch X Y t r := by
  rw [← s.sum_attach]
  change ∑ i : s, branch X Y (reduce t s a p m) i =
    ∑ i : s, a i • branch X Y t i
  apply Finset.sum_congr rfl
  intro i _
  apply Prod.ext <;> funext g <;>
    simp only [branch,single,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,reduce,
      Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_self_sqrt (p i i.property)] <;> congr 1 <;> ring

end FlagOrder