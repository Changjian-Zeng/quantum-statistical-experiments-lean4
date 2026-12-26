import QuantumCommon.PulseSplit
import QuantumCommon.PulseRows
import QuantumCommon.PulseRecoverCenter

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}

variable {I : Type} {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {z : ℂ}

def pulsePresented (Ω : Set ℂ) (H : PulseSpace ι κ) (F : ℂ → PulseSpace ι κ)
    (P : I → Matrix ι ι ℂ) (Q : I → Matrix κ κ ℂ) : Prop :=
  ∀ i, ∃ D : PulseSpace ι κ, IsSelfAdjoint D ∧
    (D=0 ∨ pulseEdge Ω F (pulseRotation H) D) ∧
    (P i,Q i) = pulseRow H D

theorem pulse_sufficient (h : PulseStrip H L Ω F X Y)
    (hp : pulsePresented Ω H F P Q) (hz : z ≠ 0)
    (he : ∀ w, trace ((z • (exp L).1)*pulseWord X w) =
      trace ((z • (exp L).2)*pulseWord Y w)) :
    ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (PulseSpace ι κ)
  obtain ⟨C,hc,hH,hL,hcom⟩ := pulse_central h
  have ht := pulse_joint_trace X Y he
  obtain ⟨Φ,Ψ,hmap⟩ := pulse_recover_center (pulseJoint X Y) (z:=z)
    hc hcom hL hz (by simpa using ht)
  refine ⟨Φ,Ψ,?_⟩
  intro i
  obtain ⟨D,hd,hD,hrow⟩ := hp i
  have hmem : D ∈ pulseJoint X Y := hD.elim (fun h₀ => h₀ ▸ zero_mem _)
    (pulse_edge_mem h hd)
  obtain ⟨V,hV,hv⟩ := pulse_row_mem _ hH hmem hcom
  have hx := congrArg Prod.fst (hrow.trans hv)
  have hy := congrArg Prod.snd (hrow.trans hv)
  simp only [Prod.fst_mul,Prod.snd_mul] at hx hy
  rw [hx,hy]
  exact hmap V hV

end QuantumCommon
