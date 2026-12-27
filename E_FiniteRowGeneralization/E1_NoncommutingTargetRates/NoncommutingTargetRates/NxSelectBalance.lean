import NxSelectGram

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r


omit [DecidableEq D] in
theorem select_sum_right {I : Type} {s : Finset I} {X Y : I → Sq W} {U : Sq W}
    (h : ∀ i ∈ s, X i * U = Y i * U) :
    (∑ i ∈ s, X i) * U = (∑ i ∈ s, Y i) * U := by
  rw [Matrix.sum_mul,Matrix.sum_mul]
  exact sum_congr rfl h

omit [DecidableEq D] in
theorem select_add_right {X Y A B U : Sq W} (h : X * U = Y * U) (h' : A * U = B * U) :
    (X + A) * U = (Y + B) * U := by rw [Matrix.add_mul,Matrix.add_mul,h,h']

omit [DecidableEq D] in
theorem select_scale_right {X Y U : Sq W} {a : ℝ} (h : X * U = Y * U) :
    (a • X) * U = (a • Y) * U := by rw [Matrix.smul_mul,Matrix.smul_mul,h]

theorem select_balance (h : Bx) (hp : P * P = P) (ha : Pᴴ = P)
    (A : Sx × Sx → Sq W)
    (hc : ∀ x ∈ countPairs univ (K/3) g, ∀ U : Sx, Commute (A x) (Occup P U))
    (hf : ∀ x ∈ countPairs univ (K/3) g, A x * OccupQ P x.2 = A x) :
    ((∑ s ∈ range (K/3+1), ∑ S : CountBlock (Fin m) s,
        SelectGram P (h.main.col S.val) 1) +
      ∑ x ∈ countPairs univ (K/3) g, SelectGram P (h.main.col x.1) (A x)) +
      (m.choose K : ℝ)⁻¹ •
        (∑ J : CountBlock (Fin m) K, ∑ i, SelectGram P ((h.tests.cols J).col i)
          (CountEffect (countPairs J.val (K/3) g) b (Real.exp (-r * K / 8)) (1:Sq W) A i)) = 1 := by
  refine occup_ext P fun U => ?_
  have he := congrArg (fun M : Sq W => M * Occup P U) (h.balance U A 1)
  refine Eq.trans ?_ he
  have hm (s : ℕ) (S : CountBlock (Fin m) s) :=
    select_gram_mode hp ha (h.main.col S.val) 1 U (Commute.one_left _)
  have ht (J : CountBlock (Fin m) K) (i : CountIndex (countPairs J.val (K/3) g)) :=
    select_gram_mode hp ha ((h.tests.cols J).col i) _ U
      (select_counts_commute A J.val U (Real.exp (-r * K / 8)) b (fun x hx => hc x hx U) i)
  refine select_add_right (select_add_right ?_ ?_) (select_scale_right ?_)
  · exact select_sum_right fun s _ => select_sum_right fun S _ => hm s S
  · exact select_sum_right fun x hx => select_gram_part hp ha (h.main.col x.1)
      (A x) U x.2 (hc x hx U) (hf x hx)
  exact select_sum_right fun J _ => select_sum_right fun i _ => ht J i

end NoncommutingTargetRates
