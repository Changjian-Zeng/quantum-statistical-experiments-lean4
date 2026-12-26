import NestEqualChain

noncomputable section
namespace NestEqual
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I]
    {B A : Sq I} {a δ : ℝ}

def current (Φ Ψ : CPTPMap I I) (a : ℝ) (X : Sq I) :=
  (1-a) • Φ.apply X + a • Ψ.apply X

theorem current_continuous (Φ Ψ : CPTPMap I I) (a : ℝ) :
    Continuous (current Φ Ψ a) := by
  have g (U : CPTPMap I I) : Continuous U.apply :=
    U.toLinearMap.continuous_of_finiteDimensional
  exact ((continuous_const (y := 1-a)).smul (g Φ)).add ((continuous_const (y := a)).smul (g Ψ))

theorem current_trace (Φ Ψ : CPTPMap I I) (a : ℝ) (X : Sq I) :
    (current Φ Ψ a X).trace = X.trace := by
  rw [current,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Φ.apply_trace,
    Ψ.apply_trace,← add_smul,sub_add_cancel,one_smul]

theorem current_herm (Φ Ψ : CPTPMap I I) (a : ℝ) (h : B.PosSemidef) :
    (current Φ Ψ a B).IsHermitian := by
  unfold current
  rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    star_trivial,star_trivial,(Φ.apply_posSemidef h).1.eq,(Ψ.apply_posSemidef h).1.eq]

theorem interior (op : ∀ᶠ T in 𝓝 A, T.IsHermitian → T.PosDef)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (Φ Ψ : CPTPMap I I) (a c : ℝ) :
    ∀ᶠ X in 𝓝 B, IsQuantumState X →
      IsQuantumState (A + c • (current Φ Ψ a B - current Φ Ψ a X)) := by
  let Y := fun X => A + c • (current Φ Ψ a B - current Φ Ψ a X)
  have y : Continuous Y := (continuous_const (y := A)).add ((continuous_const (y := c)).smul
    ((continuous_const (y := current Φ Ψ a B)).sub (current_continuous Φ Ψ a)))
  have e : Y B = A := by simp [Y]
  have f : Tendsto Y (𝓝 B) (𝓝 A) := e ▸ y.tendsto B
  filter_upwards [f.eventually op] with X p h
  constructor
  · apply Matrix.PosDef.posSemidef
    apply p
    exact ha.1.1.add (((current_herm Φ Ψ a hb.1).sub (current_herm Φ Ψ a h.1)).smul
      (show IsSelfAdjoint c by simp [IsSelfAdjoint]))
  · rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,current_trace,current_trace,
      h.2,hb.2,sub_self,smul_zero,add_zero,ha.2]

theorem blend_constant (Φ : CPTPMap I I) (ha : IsQuantumState A)
    (dl : 0 < δ) (du : δ ≤ 1) :
    ∃ Γ : CPTPMap I I, ∀ X : Sq I, IsQuantumState X →
      Γ.apply X = (1-δ) • Φ.apply X + δ • A := by
  obtain ⟨U,u⟩ := constant_state_channel I _ ha
  obtain ⟨Γ,t⟩ := convex_channel Φ U (sub_nonneg.mpr du) dl.le (sub_add_cancel _ _)
  refine ⟨Γ,fun X h => ?_⟩
  rw [t,u,h.2,one_smul]

end NestEqual
#print axioms NestEqual.current
#print axioms NestEqual.current_continuous
#print axioms NestEqual.current_trace
#print axioms NestEqual.current_herm
#print axioms NestEqual.interior
#print axioms NestEqual.blend_constant
