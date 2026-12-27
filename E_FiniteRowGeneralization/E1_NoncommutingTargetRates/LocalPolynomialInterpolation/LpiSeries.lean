import LpiSymbol

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {σ : Type}
local notation "Pol" => MvPolynomial σ ℂ

theorem move_move (s t : Pol) (g : ℕ → Pol) (n : ℕ) :
    SeriesMove s (SeriesMove t g) n = SeriesMove (t+s) g n := by
  let f (i k : ℕ) := (n.choose (i+k) * (i+k).choose i) •
    (s^(n-(i+k)) * (t^k * g i))
  refine Eq.trans ?_ ((Finset.sum_range_diag_flip (n+1) f).trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold f
    rw [Nat.add_sub_of_le hij,mul_smul_comm,smul_smul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show n+1-i = n-i+1 by omega,add_pow,Finset.sum_mul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold f
    rw [Nat.choose_mul (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      Nat.sub_add_eq, nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul]
    ring

theorem move_congr (I : Ideal Pol) (t : Pol) (g h : ℕ → Pol) (n : ℕ)
    (he : ∀ j, g j - h j ∈ I) :
    SeriesMove t g n - SeriesMove t h n ∈ I := by
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [← smul_sub,← mul_sub]
  exact I.nsmul_mem (I.mul_mem_left _ (he j)) _

theorem move_hom (t : Pol) (ht : t.IsHomogeneous 1) (g : ℕ → Pol)
    (hg : ∀ i, (g i).IsHomogeneous i) (n : ℕ) :
    (SeriesMove t g n).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro j hj
  have e : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have h : (t^(n-j) * g j).IsHomogeneous n := by
    simpa only [one_mul,Nat.sub_add_cancel e] using (ht.pow (n-j)).mul (hg j)
  exact (homogeneousSubmodule σ ℂ n).nsmul_mem h _


end LocalPolynomialInterpolation
