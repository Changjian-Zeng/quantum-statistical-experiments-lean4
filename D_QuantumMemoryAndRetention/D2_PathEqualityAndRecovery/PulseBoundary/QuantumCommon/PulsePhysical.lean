import QuantumCommon.PulseFlat
import QuantumCommon.PulseClosedRecovery
import QuantumCommon.PulseRecoverFamilyEdge
import QuantumCommon.PulseWordRegularFamily

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}


variable {I τ : Type} [Fintype τ] [DecidableEq τ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {z : ℂ} {W : ℝ → Matrix τ τ ℂ} {ω : Matrix τ τ ℂ}
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


variable {K : CPTPMap (ι × τ) (κ × τ)} {D : Matrix τ τ ℂ}
  {T : ℂ → Fin K.krausLen → Matrix (κ × τ) (ι × τ) ℂ}
  {Λ : Set ℂ}

open Complex.HadamardThreeLines
variable {U : ℂ → Matrix (ι × τ) (ι × τ) ℂ}
  {J : ℂ → Matrix (κ × τ) (κ × τ) ℂ}


set_option maxHeartbeats 2200000 in
theorem pulse_physical [Nonempty ι] [Nonempty κ]
    (h : PulseStrip H L Ω F X Y)
    (dF : HasDerivAt F ((2:ℂ)⁻¹ • (L-H)) 0)
    (hu : ∀ t : ℝ, star (F (t*Complex.I)) * F (t*Complex.I) = 1)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (hw₀ : W 0 = 1) (dw : HasDerivAt W 0 0)
    (ha : ω.PosDef) (hω : trace ω = 1)
    (hΛ : IsPreconnected Λ) (haxis : ∀ t : ℝ, t*Complex.I ∈ Λ)
    (hopen : verticalStrip 0 1 ⊆ Λ)
    (hU : pulseRegular Λ U) (hJ : pulseRegular Λ J)
    (uval : ∀ t : ℝ, U (t*Complex.I) = X t ⊗ₖ W t)
    (jval : ∀ t : ℝ, J (t*Complex.I) = (Y t ⊗ₖ W t)ᴴ)
    (hedge : ∀ z : ℂ, z.re = 1 → ∃ V : Matrix (κ × τ) (κ × τ) ℂ,
      K.apply (U z * (pulseState L.1 ⊗ₖ ω) * (U z)ᴴ) ≤
        V * (pulseState L.2 ⊗ₖ ω) * Vᴴ ∧ J z * V = 1) :
    K.apply (pulseState L.1 ⊗ₖ ω) = pulseState L.2 ⊗ₖ ω ∧
    pulseFamily K (pulseState L.1 ⊗ₖ ω) U J 1 =
      (fun j => K.kraus j * CFC.sqrt (pulseState L.1 ⊗ₖ ω)) ∧
    ∀ j t, K.kraus j * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K.kraus j := by
  obtain ⟨hr,ht,_⟩ := pulse_normalized (H:=L.1) (congrArg Prod.fst h.right)
  obtain ⟨hs,ht',_⟩ := pulse_normalized (H:=L.2) (congrArg Prod.snd h.right)
  let E := pulseFamily K (pulseState L.1 ⊗ₖ ω) U J
  obtain ⟨han,hc,hb⟩ := pulse_family_regular K (pulseState L.1 ⊗ₖ ω) hU hJ
  have hT : PulseTest X Y W (pulseState L.1) ω K Λ E :=
    ⟨hΛ,haxis,han,by intro t j; simp only [E,pulseFamily,uval,jval]⟩
  have hcl : PulseClosed K Λ E (pulseState L.2 ⊗ₖ ω) := by
    refine ⟨hopen,hc,hb,?_⟩
    intro z hz
    obtain ⟨V,he,hj⟩ := hedge z hz
    exact pulse_family_edge (U:=U) (J:=J) K (hr.kronecker ha).posSemidef
      (hs.kronecker ha).posSemidef z he hj
  obtain ⟨hx,hy,dx,dy,_,_⟩ := pulse_strip_regular h dF
  obtain ⟨ux,uy⟩ := pulse_strip_unitary h hu
  have hb' := pulse_closed_small hT hcl ux uy hw hr ha ht ht' hω
  have hv := pulse_flat hT hb' hr ht ha hω hx hy hw₀ dx dy dw
  obtain ⟨hk,hi⟩ := pulse_data hT hv hr ha uy hw (ht.trans ht'.symm) (pulse_closed_right hcl)
  refine ⟨hk,?_,hi⟩
  obtain ⟨b,hb₁,hl⟩ := pulse_recover_approach hcl.interior hcl.continuous
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  exact hb₁.mono (fun k hk => (hv (b k) hk).symm)

end QuantumCommon
