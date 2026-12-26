import QuantumCommon.Core
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

namespace QuantumCommon

/-- A nonzero commutator shift forces nilpotence in finite dimension.
Neither a spectral decomposition nor Hermiticity of H is required. -/
theorem shift_nilpotent {ι : Type} [Fintype ι] [DecidableEq ι]
    {H E : Matrix ι ι ℂ} {δ : ℂ} (hd : δ ≠ 0) (hc : H * E - E * H = δ • E) :
    IsNilpotent E := by
  let A : Module.End ℂ (Matrix ι ι ℂ) :=
    { toFun := fun Z => H * Z - Z * H
      map_add' := fun X Y => by rw [mul_add,add_mul,add_sub_add_comm]
      map_smul' := fun c X => by
        change H * (c • X) - (c • X) * H = c • (H * X - X * H)
        rw [mul_smul_comm,smul_mul_assoc,smul_sub] }
  have he (n : ℕ) : H * E^n - E^n * H = ((n : ℂ) * δ) • E^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (H * E^n - E^n * H) * E + E^n * (H * E - E * H) := by
          rw [pow_succ,sub_mul,mul_sub,mul_assoc H,mul_assoc (E^n) H,
            mul_assoc (E^n) E,sub_add_sub_cancel]
        _ = _ := by
          rw [ih,hc,smul_mul_assoc,mul_smul_comm,← add_smul,Nat.cast_succ,
            add_mul,one_mul,pow_succ]
  by_contra hn
  have hi : Function.Injective (fun n : ℕ => (n : ℂ) * δ) := by
    intro n m h
    exact Nat.cast_injective (mul_right_cancel₀ hd h : (n : ℂ) = m)
  apply Set.infinite_range_of_injective hi
  apply A.finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := E^n)
    ⟨Module.End.mem_eigenspace_iff.mpr (he n),fun hz => hn ⟨n,hz⟩⟩

end QuantumCommon
