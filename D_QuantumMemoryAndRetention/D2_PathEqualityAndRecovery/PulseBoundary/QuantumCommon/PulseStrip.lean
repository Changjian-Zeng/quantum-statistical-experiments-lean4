import QuantumCommon.PulseOrbit
import QuantumCommon.PulseReturnRotation
import QuantumCommon.PulseReturnEntries
import QuantumCommon.PulseBoundary

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}


structure PulseStrip (H L : PulseSpace ι κ) (Ω : Set ℂ) (F : ℂ → PulseSpace ι κ)
    (X : ℝ → Matrix ι ι ℂ) (Y : ℝ → Matrix κ κ ℂ) : Prop where
  left : star H = H
  right : star L = L
  connected : IsPreconnected Ω
  axis : ∀ t : ℝ, (t:ℂ)*Complex.I ∈ Ω
  analytic : AnalyticOnNhd ℂ F Ω
  origin : F 0 = 1
  tip : ∃ P : ℝ → PulseSpace ι κ, AnalyticAt ℝ P 0 ∧
    ∀ᶠ t : ℝ in atTop, F (t*Complex.I) = P (Real.exp (-Real.pi*t/2))
  samples : ∀ t, (X t,Y t) = pulseRotation H t * F (t*Complex.I) * pulseRotation (-L) t

theorem pulse_strip_analytic (h : PulseStrip H L Ω F X Y) :
    AnalyticOnNhd ℝ (fun t : ℝ => F (t*Complex.I)) Set.univ := by
  intro t _
  have ha : AnalyticAt ℝ F ((t:ℂ)*Complex.I) := (h.analytic _ (h.axis t)).restrictScalars
  have hb : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)*Complex.I) t :=
    (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
  exact ha.comp (f:=fun x : ℝ => (x:ℂ)*Complex.I) hb

theorem pulse_separate (h : PulseStrip H L Ω F X Y) :
    ∀ s t : ℝ, pulseRotation H s * F (t*Complex.I) * pulseRotation (-L) s ∈
      pulseJoint X Y := by
  obtain ⟨P,hP,hq⟩ := h.tip
  have he : star (-L) = -L := by rw [star_neg,h.right]
  apply pulse_return (pulseJoint X Y) (pulseRotation H) (pulseRotation (-L))
    (fun t => F (t*Complex.I)) P (fun t => Real.exp (-Real.pi*t/2))
    (pulse_rotation_add H) (pulse_rotation_add (-L))
    (pulse_rotation_star h.left) (pulse_rotation_star he) (pulse_strip_analytic h) hP _ hq
  · exact Eventually.of_forall fun t => by
      rw [← h.samples]
      exact StarAlgebra.subset_adjoin ℂ (Set.range (fun a => (X a,Y a))) (Set.mem_range_self t)
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun t => (Real.exp_pos _).ne')⟩
    apply Real.tendsto_exp_atBot.comp
    exact (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)).atBot_div_const
      (by norm_num : (0:ℝ)<2)

theorem pulse_edge_mem (h : PulseStrip H L Ω F X Y)
    {D : PulseSpace ι κ} (hd : IsSelfAdjoint D) (he : pulseEdge Ω F (pulseRotation H) D) :
    D ∈ pulseJoint X Y := by
  have he' : star (-L) = -L := by rw [star_neg,h.right]
  have h₀ : (fun t : ℝ => F (t*Complex.I)) 0 = 1 := by simpa using h.origin
  exact pulse_boundary (pulseJoint X Y) h.connected (by simpa using h.axis 0)
    h.analytic (pulse_rotation_star h.left) (fun s => mul_eq_one_comm.mp (pulse_rotation_star h.left s))
    (pulse_conjugate h₀ (pulse_rotation_star he') (pulse_separate h)) hd he

end QuantumCommon
