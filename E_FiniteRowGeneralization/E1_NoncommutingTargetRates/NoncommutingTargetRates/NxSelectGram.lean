import NxSelectLow

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r


scoped notation "SelectGram" => (fun {m n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (P : Sq D) (f : Fin n → Finset (Fin m) → ℝ) (E : Sq (Fin m → D)) =>
  ∑ i, (OccupSum P (f i))ᴴ * E * OccupSum P (f i))

theorem select_gram_col (hp : P * P = P) (ha : Pᴴ = P)
    (f : Sx → ℝ) (E : Sq W) (U : Sx) (he : Commute E (Occup P U)) :
    (OccupSum P f)ᴴ * E * OccupSum P f * Occup P U =
      (f U)^2 • E * Occup P U := by
  have hu := occup_sum_mul hp f U
  rw [occup_sum_star ha,Matrix.mul_assoc,hu,Matrix.mul_smul,
    Matrix.mul_assoc,he.eq,← Matrix.mul_assoc,hu,Matrix.smul_mul,
    smul_smul,← he.eq,Matrix.smul_mul]
  rw [← Complex.ofReal_mul,Complex.coe_smul,sq]

theorem select_gram_mode (hp : P * P = P) (ha : Pᴴ = P) {n : ℕ}
    (f : Fin n → Sx → ℝ) (E : Sq W) (U : Sx) (he : Commute E (Occup P U)) :
    SelectGram P f E * Occup P U = (∑ i, (f i U)^2 • E) * Occup P U := by
  rw [Matrix.sum_mul,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => select_gram_col hp ha (f i) E U he

theorem select_gram_part (hp : P * P = P) (ha : Pᴴ = P) {n : ℕ}
    (f : Fin n → Sx → ℝ) (E : Sq W) (U R : Sx) (he : Commute E (Occup P U))
    (hf : E * OccupQ P R = E) :
    SelectGram P f E * Occup P U =
      (if R ⊆ U then ∑ i, (f i U)^2 • E else 0) * Occup P U := by
  rw [select_gram_mode hp ha f E U he]
  split
  · rfl
  next h =>
    have hh : E * Occup P U = 0 := by
      conv_lhs => rw [← hf,Matrix.mul_assoc,occup_q_mul hp,ite_eq_right h,Matrix.mul_zero]
    simp only [Matrix.sum_mul,Matrix.smul_mul,hh,smul_zero,sum_const_zero,Matrix.zero_mul]

theorem select_counts_commute (A : Sx × Sx → Sq W) (J U : Sx) (η b : ℝ)
    (h : ∀ x ∈ countPairs univ (K/3) g, Commute (A x) (Occup P U))
    (i : CountIndex (countPairs J (K/3) g)) :
    Commute (CountEffect (countPairs J (K/3) g) b η (1:Sq W) A i) (Occup P U) := by
  have hs : countPairs J (K/3) g ⊆ countPairs univ (K/3) g := by
    rw [count_filter (subset_univ J)]
    exact filter_subset _ _
  rcases i with (_ | ⟨i,t⟩)
  · exact Commute.one_left _
  have he := ((h i (hs i.property)).smul_left (Real.exp b)⁻¹).smul_left η
  cases t
  · exact (Commute.one_left _).sub_left he
  · exact (Commute.one_left _).add_left he

end NoncommutingTargetRates
