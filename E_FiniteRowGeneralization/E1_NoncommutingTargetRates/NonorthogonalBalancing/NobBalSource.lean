import NobBalCompress
import NobDegCount

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T B : Type} [Fintype D] [DecidableEq D] [Fintype B] {m g : ℕ}

def balSource (m g : ℕ) (P : T → Sq D) (Z : T → Sq ((Fin m → D) × B)) (a : T) :
    Submodule ℂ (Matrix (Fin m → D) ((Fin m → D) × B) ℂ) where
  carrier := {K | slotDegree g K ∧
    ∀ i, i ≠ a → Tens m (P i) * K * Z i = K * Z i}
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨fun t => ?_,fun i hi => ?_⟩
    · exact (degreeSpace _ _ _).add_mem (hu t) (hv t)
    rw [Matrix.mul_add,Matrix.add_mul,hu' i hi,hv' i hi,Matrix.add_mul]
  zero_mem' := by
    refine ⟨fun _ => ?_,by simp⟩
    exact (degreeSpace D m g).zero_mem
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    refine ⟨fun t => ?_,fun i hi => ?_⟩
    · exact (degreeSpace _ _ _).smul_mem c (hu t)
    rw [Matrix.mul_smul,Matrix.smul_mul,hu' i hi,Matrix.smul_mul]

theorem bal_rank (P : T → Sq D) (Z : T → Sq ((Fin m → D) × B)) (a : T) :
    Module.finrank ℂ (balSource m g P Z a) ≤
      Fintype.card B * Module.finrank ℂ (degreeSpace D m g) := by
  let S := balSource m g P Z a
  let f : S →ₗ[ℂ] (B → degreeSpace D m g) :=
    { toFun := fun u b => ⟨u.val.submatrix id (fun x => (x,b)),u.property.1 b⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    ext x y
    exact congrArg (fun (z : degreeSpace D m g) => z.val x y.1) (congrFun h y.2)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] using h

end NonorthogonalBalancing
