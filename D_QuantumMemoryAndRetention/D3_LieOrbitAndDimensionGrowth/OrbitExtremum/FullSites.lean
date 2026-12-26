import StableSites
import ShiftWindow
import LegalBox

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator
variable {d h : ℕ} {X : Fin h → Space d}

theorem full_sites (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let p := finrank ℝ (directions X a)
    ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d),
      siteFamily X a (fun Q : PulseData X a => Q.K) (openTrace ∘ PulseData.line) P = directions X a ∧
      (∀ i, tsupport (D i) ⊆ P.Kᶜ) ∧
      Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))) ∧
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
      let L := fun v => anchor (X a) + doubledField (lineField S) (1,v)
      ContDiffAt ℝ 1 L 0 ∧
      (∀ v, L v - anchor (X a) ∈ directions X a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (r : Coordinates p → directions X a) (t : ℝ),
        ContDiffAt ℝ 1 r 0 ∧ 0 < t ∧ t < min ε 1 ∧
        IsOpen (r '' amplitudeBox p t) ∧
        (∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (r u).val ∧
          Function.Surjective (fderiv ℝ r u) ∧ Filter.map r (𝓝 u) = 𝓝 (r u) ∧
          ∃ Q : PulseData X a, Q.Z = pulseLog X a P.Z j D (1,u) ∧
            Q.K = P.K ∪ ⋃ i, tsupport (D i)) ∧
        ∃ z ∈ amplitudeBox p t, ∃ δ > 0, closedBall z δ ⊆ amplitudeBox p t ∧
          IsFaithfulState (gibbs (L z)) ∧ degree (directions X a) (L z) = 2 * exponent X a ∧
          degree (directions X a) (gibbs (L z)) = 2 * exponent X a ∧
          ∃ v : Fin (2 * exponent X a) → Coordinates p,
            LinearIndependent ℝ (fun i =>
              action (fderiv ℝ r z (v i)).val (gibbs (L z))) := by
  intro p
  obtain ⟨P,j,y,D,S,_,eq,out,dj,hs,reg,mem,chart⟩ :=
    stable_sites (K := fun P : PulseData X a => P.K) hf a PulseData.compact
      PulseData.Z PulseData.line PulseData.measurable PulseData.mem PulseData.bounded
      PulseData.outside PulseData.line_eq (pulse_extension X a) (pulse_jump X a)
  refine ⟨P,j,y,D,S,eq,out,dj,hs,reg,mem,?_⟩
  intro ε hε
  obtain ⟨r,t,cr,ht,lt,op,all,res⟩ := chart ε hε
  refine ⟨r,t,cr,ht,lt,op,?_,res⟩
  intro u hu
  obtain ⟨e,b,m⟩ := all u hu
  exact ⟨e,b,m,legal_box P j D out dj (lt_min_iff.mp lt).2 hu⟩

end LieMemory
