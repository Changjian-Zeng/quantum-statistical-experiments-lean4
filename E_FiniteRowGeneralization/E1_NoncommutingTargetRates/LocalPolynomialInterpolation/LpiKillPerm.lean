import LpiKillCoeff

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates CongruentForms SupportCompletion
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

scoped notation "KillTest" => (fun {α : Type} {m : ℕ} (Z : Fin m → α × α → ℂ)
    (a : α × α) => ∑ j, C (σ := Fin m) (Z j a) * X (R := ℂ) j)

omit [DecidableEq D] in
theorem kill_reindex (A : Sq (Fin n → D)) (ha : SlotSymm A) (Z : Fin n → D × D → ℂ)
    (e : Equiv.Perm (Fin n)) :
    (∑ a, ∑ b, A a b * ∏ j, Z (e j) (a j,b j)) =
      ∑ a, ∑ b, A a b * ∏ j, Z j (a j,b j) := by
  let T := e.symm.arrowCongr (Equiv.refl D)
  rw [← T.sum_comp (fun a => ∑ b, A a b * ∏ j, Z (e j) (a j,b j))]
  refine sum_congr rfl fun a _ => ?_
  rw [← T.sum_comp (fun b => A (T a) b * ∏ j, Z (e j) ((T a) j,b j))]
  refine sum_congr rfl fun b _ => ?_
  change A (a ∘ e) (b ∘ e) * (∏ j, Z (e j) (a (e j),b (e j))) = _
  rw [ha]
  exact congrArg (A a b * ·) (Equiv.prod_comp e (fun j => Z j (a j,b j)))

omit [DecidableEq D] in
theorem kill_identity (A : Sq (Fin n → D)) (ha : SlotSymm A) (Z : Fin n → D × D → ℂ) :
    (aeval (KillTest Z) (Symbolic A) : MvPolynomial (Fin n) ℂ).coeff (KillMask id) =
      ((KillPerms n).card : ℂ) * (∑ a, ∑ b, A a b * ∏ j, Z j (a j,b j)) := by
  simp only [map_sum,map_mul,map_prod,aeval_X,aeval_C,coeff_sum]
  have he (a b : Fin n → D) :
      ((algebraMap ℂ (MvPolynomial (Fin n) ℂ) (A a b)) *
        ∏ j, KillTest Z (a j,b j)).coeff (KillMask id) =
      ∑ f ∈ KillPerms n, A a b * ∏ j, Z (f j) (a j,b j) := by
    change (C (A a b) * ∏ j, KillTest Z (a j,b j)).coeff (KillMask id) = _
    rw [coeff_C_mul,kill_coeff (fun i j => Z j (a i,b i)),mul_sum]
  rw [← nsmul_eq_mul,← sum_const]
  simp_rw [he]
  simp_rw [sum_comm (t := KillPerms n)]
  refine sum_congr rfl fun f hf => ?_
  exact kill_reindex A ha Z (Equiv.ofBijective _ (kill_perms f hf))

end LocalPolynomialInterpolation
