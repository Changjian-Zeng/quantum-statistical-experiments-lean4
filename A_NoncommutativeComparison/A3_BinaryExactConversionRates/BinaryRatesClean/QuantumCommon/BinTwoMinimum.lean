import QuantumCommon.BinActivation
import QuantumCommon.BinTwoLift
import QuantumCommon.BinOne
import QuantumCommon.BinTwoSame

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}


def binTwoAux : Fin 2 → Sq (Fin 2) := ![realDiag binTwoD, vecProj binTwoE]

theorem binTwoAux_states : ∀ i, IsQuantumState (binTwoAux i) :=
  binActivation_states binTwoD_pos binTwoD_sum binTwoE_unit

theorem binTwoAux_noncommuting : binTwoAux 0 * binTwoAux 1 ≠ binTwoAux 1 * binTwoAux 0 := by
  intro h
  have h01 := congrArg (fun M : Sq (Fin 2) => M 0 1) h
  change (realDiag binTwoD * vecProj binTwoE) 0 1 = (vecProj binTwoE * realDiag binTwoD) 0 1 at h01
  rw [realDiag, diagonal_mul, mul_diagonal] at h01
  have he : vecProj binTwoE 0 1 = ((1/2:ℝ) : ℂ) :=
    (mul_comm _ _).trans (binTwoE_weight 0)
  norm_num [he,binTwoD] at h01

omit [Fintype I] in
theorem binTwoAux_tensor (x : I → ℝ) (u : I → ℂ) :
    (fun i : Fin 2 => ![realDiag x,vecProj u] i ⊗ₖ binTwoAux i) =
      ![realDiag (binTwoLift x binTwoD),vecProj (binTwoVec u binTwoE)] := by
  rw [binTwoDiag, binTwoProj]
  funext i
  fin_cases i <;> rfl

theorem binTwoAux_exact {x : I → ℝ} {y : G → ℝ} {u : I → ℂ} {v : G → ℂ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (tx : ∑ i, x i = 1) (ty : ∑ i, y i = 1)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (h : ∀ t : ℝ, 0 < t →
      (∑ i, ((y i * (4/5)+t)⁻¹ + (y i * (1/5)+t)⁻¹) * (star (v i)*v i).re / 2) ≤
      ∑ i, ((x i * (4/5)+t)⁻¹ + (x i * (1/5)+t)⁻¹) * (star (u i)*u i).re / 2) :
    Exact (fun i : Fin 2 => ![realDiag x,vecProj u] i ⊗ₖ binTwoAux i)
      (fun i => ![realDiag y,vecProj v] i ⊗ₖ binTwoAux i) := by
  rw [binTwoAux_tensor, binTwoAux_tensor]
  apply (binScalar_iff (binTwoPos hx binTwoD_pos) (binTwoPos hy binTwoD_pos)
    (binTwoSum tx binTwoD_sum) (binTwoSum ty binTwoD_sum)
    (binTwoUnit hu binTwoE_unit) (binTwoUnit hv binTwoE_unit)).mpr
  intro t ht
  rw [binTwoExpand, binTwoExpand]
  exact h t ht

/-- The least dimension is over all finite auxiliary pairs, with no
    restriction on their spectra. The exhibited pair does not commute. -/
theorem binTwoMinimum :
    ∃ (A : Fin 2 → Sq (Fin 3)) (B : Fin 2 → Sq (Fin 2)),
      (∀ i, IsQuantumState (A i)) ∧ (∀ i, IsQuantumState (B i)) ∧
      ¬ Exact A B ∧
      Exact (fun i => A i ⊗ₖ binPair 1510 i) (fun i => B i ⊗ₖ binPair 1510 i) ∧
      Exact (fun i => A i ⊗ₖ binTwoAux i) (fun i => B i ⊗ₖ binTwoAux i) ∧
      IsLeast {d : ℕ | ∃ C : Fin 2 → Sq (Fin d), (∀ i, IsQuantumState (C i)) ∧
        Exact (fun i => A i ⊗ₖ C i) (fun i => B i ⊗ₖ C i)} 2 := by
  obtain ⟨x,y,u,v,a,b,r,hx,hy,tx,ty,hu,hv,hr,ha,hb,hx₀,hy₀,hi,⟨t,ht,hbad⟩,htwo⟩ := binTwoSame
  have hno : ¬ Exact ![realDiag x,vecProj u] ![realDiag y,vecProj v] :=
    fun h => hbad.not_ge (binScalar_necessary hx hy hu hv h t ht)
  have hd := binTwoAux_exact hx hy tx ty hu hv htwo
  refine ⟨_,_,binActivation_states hx tx hu,binActivation_states hy ty hv,hno,?_,hd,
    ⟨⟨binTwoAux,binTwoAux_states,hd⟩,?_⟩⟩
  · have hI : BinInterval (binEffects (binScalarColumn u)) (binEffects (binScalarColumn v)) a b :=
      fun z hz hzu => (binScalar_order u v).mpr (hi z hz hzu)
    have h := binCatalytic hx hy tx ty (binScalar_gram hu) (binScalar_gram hv)
      hr ha hb hx₀ hy₀ hI (N := 1510) (by norm_num)
    rw [binScalar_proj, binScalar_proj] at h
    exact h
  · rintro d ⟨C,hc,h⟩
    simpa only [Fintype.card_fin] using binOne_card hc hc hno h
end QuantumCommon
