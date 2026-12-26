import QuantumFlags.CycleStates
import QuantumFlags.FiniteSeparation
import QuantumFlags.TraceRadius
import QuantumFlags.ChannelOps

/-! Transfer exclusion to the finite-ordinal experiments, keeping the physical
catalyst fixed. The output permutation is common to both rows. -/
namespace QuantumFlags
open Matrix ZeroInterDuality
open scoped ComplexOrder MatrixOrder Kronecker

private theorem source_unflatten {O : Type} [Fintype O]
    (U V : Matrix O O ℂ) (h : HasPureReturn (flatSource 0) (flatSource 1) U V) :
    HasPureReturn sourceLeft sourceRight U V := by
  obtain ⟨J,H,fj,dj,fh,dh,a,b,x,y,hf,ret⟩ := h
  have changeSource : CommonChannel sourceLeft sourceRight (flatSource 0) (flatSource 1) := by
    apply channel_reindex sourceIndex.symm
    · intro i j
      change sourceLeft i j =
        sourceLeft (sourceIndex (sourceIndex.symm i)) (sourceIndex (sourceIndex.symm j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · intro i j
      change sourceRight i j =
        sourceRight (sourceIndex (sourceIndex.symm i)) (sourceIndex (sourceIndex.symm j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨J,H,fj,dj,fh,dh,a,b,x,y,hf,channel_comp
    (channel_keep changeSource (rayState a x) (rayState b y)) ret⟩

theorem flat_no_flag :
    ¬ HasPureReturn (flatSource 0) (flatSource 1) (flatTarget 0) (flatTarget 1) :=
  fun h => no_flag_return (source_unflatten _ _ h)

theorem flat_no_padded {D : Type} [Fintype D] [DecidableEq D]
    (U : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ) (hu : U.PosSemidef) (ht : U.trace = 1)
    (hdist : (CFC.abs (U - zeroPad D (flatTarget 0))).trace.re / 2 ≤ 10 * eta) :
    ¬ HasPureReturn (flatSource 0) (flatSource 1) U (zeroPad D (flatTarget 1)) :=
  fun h => no_pure_trace_radius U hu ht hdist (source_unflatten _ _ h)

/-- A simultaneous decomposition of the specified auxiliary matrices. -/
def HasPureDecomposition {c : ℕ} (C : Experiment 2 c) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (a b : J → ℝ) (x y : J → Fin c → ℂ),
    PureFlags a b x y ∧ C 0 = rayState a x ∧ C 1 = rayState b y

theorem pure_of_catalytic {d m c : ℕ} (X : Experiment 2 d) (Y : Experiment 2 m)
    (C : Experiment 2 c) (hf : HasPureDecomposition C) (ret : CatalyticConvertibleWith X Y C) :
    HasPureReturn (X 0) (X 1) (Y 0) (Y 1) := by
  obtain ⟨J,fj,dj,a,b,x,y,p,l,r⟩ := hf
  obtain ⟨Φ,hΦ⟩ := ret
  have pre : CommonChannel (X 0 ⊗ₖ C 0) (X 1 ⊗ₖ C 1)
      (X 0 ⊗ₘ C 0) (X 1 ⊗ₘ C 1) := by
    apply channel_reindex (@finProdFinEquiv d c) <;>
      intro i j <;> rw [Matrix.kroneckerMap_apply, matTensor_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have main : CommonChannel (X 0 ⊗ₘ C 0) (X 1 ⊗ₘ C 1)
      (Y 0 ⊗ₘ C 0) (Y 1 ⊗ₘ C 1) :=
    ⟨Fin Φ.r,inferInstance,Φ.K,Φ.trace_preserving,hΦ 0,hΦ 1⟩
  have post : CommonChannel (Y 0 ⊗ₘ C 0) (Y 1 ⊗ₘ C 1)
      (C 0 ⊗ₖ Y 0) (C 1 ⊗ₖ Y 1) := by
    apply channel_reindex ((@finProdFinEquiv m c).symm.trans (Equiv.prodComm _ _)) <;>
      intro i j <;> rw [Matrix.kronecker_apply, matTensor_apply] <;> exact mul_comm _ _
  refine ⟨J,Fin c,fj,dj,inferInstance,inferInstance,a,b,x,y,p,?_⟩
  rw [← l,← r]
  exact channel_comp (channel_comp pre main) post

theorem flat_no_pure_catalyst {c : ℕ} (C : Experiment 2 c) (hf : HasPureDecomposition C) :
    ¬ CatalyticConvertibleWith flatSource flatTarget C :=
  fun ret => flat_no_flag (pure_of_catalytic flatSource flatTarget C hf ret)

end QuantumFlags
