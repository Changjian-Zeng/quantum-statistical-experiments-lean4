import QuantumCommon.BinScalarPure
import QuantumCommon.BinThree
import QuantumCommon.BinCatalytic

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}


theorem binActivation_states {x : I → ℝ} {u : I → ℂ} (hx : ∀ i, 0 < x i)
    (tx : ∑ i, x i = 1) (hu : star u ⬝ᵥ u = 1) :
    ∀ i : Fin 2, IsQuantumState (![realDiag x,vecProj u] i) := by
  have h0 : IsQuantumState (realDiag x) := by
    refine ⟨(realDiag_pos hx).posSemidef, ?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, tx, Complex.ofReal_one]
  have h1 : IsQuantumState (vecProj u) := by
    exact ⟨vecProj_posSemidef _, by rw [vecProj, trace_vecMulVec,dotProduct_comm,hu]⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- The shifted interval criterion on a proper column space does not
    guarantee a conversion with no auxiliary system. -/
theorem binActivation :
    ∃ (A : Fin 2 → Sq (Fin 3)) (B : Fin 2 → Sq (Fin 2)),
      (∀ i, IsQuantumState (A i)) ∧ (∀ i, IsQuantumState (B i)) ∧
      (∀ i, IsQuantumState (binPair 1510 i)) ∧ ¬ Exact A B ∧
      Exact (fun i => A i ⊗ₖ binPair 1510 i) (fun i => B i ⊗ₖ binPair 1510 i) := by
  obtain ⟨x,y,u,v,a,b,r,hx,hy,tx,ty,hu,hv,hr,ha,hb,hx₀,hy₀,hi,t,ht,hbad⟩ := binThree
  refine ⟨_,_,binActivation_states hx tx hu,binActivation_states hy ty hv,
    binStart_states 1510,fun h => hbad.not_ge (binScalar_necessary hx hy hu hv h t ht),?_⟩
  have hI : BinInterval (binEffects (binScalarColumn u)) (binEffects (binScalarColumn v)) a b :=
    fun z hz hzu => (binScalar_order u v).mpr (hi z hz hzu)
  have h := binCatalytic hx hy tx ty (binScalar_gram hu) (binScalar_gram hv)
    hr ha hb hx₀ hy₀ hI (N := 1510) (by norm_num)
  rw [binScalar_proj, binScalar_proj] at h
  exact h
end QuantumCommon
