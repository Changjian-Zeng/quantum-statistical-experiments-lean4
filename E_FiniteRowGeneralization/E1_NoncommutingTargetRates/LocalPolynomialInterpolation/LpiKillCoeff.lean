import LpiEncode

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates CongruentForms SupportCompletion
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

scoped notation "KillMask" => (fun {m : ℕ} (f : Fin m → Fin m) =>
  ∑ j, Finsupp.single (f j) (1:ℕ))

scoped notation "KillPerms" => (fun m : ℕ =>
  Finset.filter (fun f => KillMask f = KillMask id) (univ : Finset (Fin m → Fin m)))

theorem kill_mask (i : Fin n) : KillMask id i = 1 := by
  simp [Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem kill_perms (f : Fin n → Fin n) (h : f ∈ KillPerms n) : Function.Bijective f := by
  have hs : Function.Surjective f := by
    intro i
    by_contra! hi
    have hv : KillMask f i = 0 := by
      simp [Finsupp.finsetSum_apply,hi]
    rw [(mem_filter.mp h).2,kill_mask] at hv
    contradiction
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

theorem kill_prod (f : Fin n → Fin n) (s : Finset (Fin n)) :
    (∏ j ∈ s, X (R := ℂ) (f j)) = monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,ih]
    unfold X
    rw [monomial_mul_monomial,mul_one]

theorem kill_coeff (Z : Fin n → Fin n → ℂ) :
    (∏ i, ∑ j, C (Z i j) * X j).coeff (KillMask id) =
      ∑ f ∈ KillPerms n, ∏ i, Z i (f i) := by
  rw [Fintype.prod_sum,coeff_sum]
  dsimp only
  rw [sum_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib,← map_prod,kill_prod,coeff_C_mul,coeff_monomial]
  split <;> simp

end LocalPolynomialInterpolation
