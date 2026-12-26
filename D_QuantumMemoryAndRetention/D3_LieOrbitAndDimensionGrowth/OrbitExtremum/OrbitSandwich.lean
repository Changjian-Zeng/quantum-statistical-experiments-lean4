import OrbitLog
import OrbitPair
import OrbitFrame
import TraceProjection
import StableExp
import RealSubspace

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

def intertwines (Q : Space d →ₗ[ℂ] Space d) (X : Space d) : Prop :=
  ∀ M, Q (X * M * X⁻¹) = X * Q M * X⁻¹

theorem intertwines.mul {Q : Space d →ₗ[ℂ] Space d} {A B : Space d}
    (ha : intertwines Q A) (hb : intertwines Q B) : intertwines Q (A * B) := by
  intro M
  calc
    _ = Q (A * (B * M * B⁻¹) * A⁻¹) := by
      rw [Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
    _ = A * (B * Q M * B⁻¹) * A⁻¹ := by rw [ha, hb]
    _ = _ := by rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]

theorem sandwich_stable {X Y : Space d} {V : Submodule ℝ (Space d)}
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hx : X.PosDef) (ha : anchor X ∈ V) (hy : Y ∈ V) :
    ∀ M ∈ V, action (anchor (exp Y * X * exp Y)) M ∈ V := by
  obtain ⟨Q,hQ,fix,_,ort⟩ := trace_projection hh
  have act {Z : Space d} (hz : Z ∈ V) : intertwines Q (exp Z) :=
    projection_exp_commute cl hz Q (fun _ => trace_nondegenerate hh) hQ ort
  have along : intertwines Q X := by
    have hx' := act ha
    change intertwines Q (exp (CFC.log X)) at hx'
    rwa [CFC.exp_log _ hx.isStrictlyPositive] at hx'
  have move := ((act hy).mul along).mul (act hy)
  have self : Y.IsHermitian := hh hy
  have hp : (exp Y * X * exp Y).PosDef := by
    have he := hx.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_isUnit (Matrix.isUnit_exp Y))
    rwa [self.exp.eq] at he
  let H := anchor (exp Y * X * exp Y)
  have realH : H.IsHermitian := cfc_predicate Real.log _
  have actH : intertwines Q (exp H) := by
    change intertwines Q (exp (CFC.log _))
    rwa [CFC.exp_log _ hp.isStrictlyPositive]
  intro M mem
  have eq := log_projection realH Q actH M
  rw [fix M (real_part_mem mem)] at eq
  exact real_of_hermitian hh (eq ▸ hQ (action H M) : action H M ∈ complexForm V)
    (action_hermitian realH (hh mem))

end LieMemory