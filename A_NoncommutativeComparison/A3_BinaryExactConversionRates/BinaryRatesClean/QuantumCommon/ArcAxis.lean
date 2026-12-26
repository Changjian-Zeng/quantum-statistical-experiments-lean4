import UseExchange

/-! Real derivatives on the two coordinate axes. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

def arcRealDiag : (ι → ℝ) →L[ℝ] Sq ι :=
  LinearMap.toContinuousLinearMap
    { toFun := realDiag
      map_add' := by
        intro x y
        ext i j : 1
        by_cases e : i = j
        · subst j
          simp [realDiag]
        · simp [realDiag, e]
      map_smul' := by
        intro a x
        ext i j : 1
        by_cases e : i = j
        · subst j
          simp [realDiag,Complex.real_smul]
        · simp [realDiag, e] }

theorem arcAxis (ha : A.PosDef) :
    HasDerivAt (fun t : ℝ => mpow A t) (mlog A) 0 := by
  let U := (ha.1.eigenvectorUnitary : Sq ι)
  let d := ha.1.eigenvalues
  have e : HasDerivAt (fun t : ℝ => fun i => d i ^ t) (fun i => Real.log (d i)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [d] using HasDerivAt.const_rpow (ha.eigenvalues_pos i) (hasDerivAt_id' (0:ℝ))
  have g := (arcRealDiag.hasFDerivAt.comp_hasDerivAt 0 e).const_mul U
  simp only [mpow_eq ha.1,mlog_eq ha.1]
  exact g.mul_const Uᴴ

theorem arcLog_hermitian (ha : A.PosDef) : (mlog A).IsHermitian := by
  rw [mlog_eq ha.1]
  have h (d : ι → ℝ) : (realDiag d)ᴴ = realDiag d := by
    ext i j : 1
    by_cases e : i = j
    · subst j
      simp [realDiag]
    · simp [realDiag,e,Ne.symm e]
  rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,h,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

end QuantumCommon
