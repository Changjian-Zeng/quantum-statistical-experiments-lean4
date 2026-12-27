import LpiKillPerm
import LpiIdeal

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates CongruentForms SupportCompletion
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

scoped notation "KillSlot" => (fun {α : Type} [DecidableEq α] {m : ℕ}
    (K : Fin m → Sq α) (x y : Fin m → α) (j : Fin m) (a : α × α) =>
    ite (Prod.fst a = x j) (K j (Prod.snd a) (y j)) 0)

theorem kill_letter (K : Fin n → Sq D) (x y : Fin n → D) (A : Sq D) :
    aeval (KillTest (KillSlot K x y)) (Letter A) =
      ∑ j, C ((A*K j) (x j) (y j)) * X j := by
  simp only [map_sum,map_mul,aeval_C,aeval_X,Finset.mul_sum]
  simp_rw [sum_comm (t := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (x j)]
  · simp only [ite_true,Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul,
      MvPolynomial.algebraMap_eq,mul_assoc]
  · intro i _ hi
    simp [hi]
  simp

theorem kill_map (P : Sq D) (K : Fin n → Sq D) (x y : Fin n → D)
    (s : Finset (Fin n)) (hk : ∀ j ∉ s, P*K j = K j) :
    Ideal.map (aeval (KillTest (KillSlot K x y))) (DefectIdeal P) ≤
      Ideal.span (X '' (s : Set (Fin n))) := by
  refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
  rintro _ ⟨a,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,kill_letter]
  refine Ideal.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ s
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_image_of_mem _ hj))
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hk j hj,sub_self,
    Matrix.mul_zero,Matrix.zero_apply,map_zero,zero_mul]
  exact Ideal.zero_mem _

end LocalPolynomialInterpolation
