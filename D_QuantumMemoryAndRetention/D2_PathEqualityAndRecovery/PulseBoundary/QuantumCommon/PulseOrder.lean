import QuantumCommon.PulsePhysical
import QuantumCommon.PulseRecoverFamilyRate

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


set_option maxHeartbeats 2600000 in
theorem pulse_order [Nonempty ι] [Nonempty κ]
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
    (hedge : ∀ z : ℂ, z.re = 1 → ∃ (V : Matrix (κ × τ) (κ × τ) ℂ)
        (R : Matrix (ι × τ) (ι × τ) ℂ) (S : Matrix (κ × τ) (κ × τ) ℂ),
      U z * (pulseState L.1 ⊗ₖ ω) * (U z)ᴴ = (trace (exp L.1))⁻¹ • R ∧
      V * (pulseState L.2 ⊗ₖ ω) * Vᴴ = (trace (exp L.2))⁻¹ • S ∧
      K.apply R ≤ S ∧ S.PosSemidef ∧ J z * V = 1)
    (hp : pulsePresented Ω H F P Q) :
    pulseRate L.2 ≤ pulseRate L.1 ∧
    (pulseRate L.1 ≤ pulseRate L.2 →
      ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i) := by
  by_cases ho : pulseRate L.1 ≤ pulseRate L.2
  · have hl : star L.1 = L.1 := congrArg Prod.fst h.right
    have hl' : star L.2 = L.2 := congrArg Prod.snd h.right
    obtain ⟨hr,_,hz⟩ := pulse_normalized hl
    obtain ⟨_,hs,_⟩ := pulse_normalized hl'
    obtain ⟨hk,hf,hi⟩ := pulse_physical (K:=K) h dF hu hw hw₀ dw ha hω hΛ haxis hopen
      hU hJ uval jval (by
        intro z he
        obtain ⟨V,R,S,hp',hq',hne,hps,hj⟩ := hedge z he
        exact ⟨V,pulse_aux_order K (U z) V hl hl' ho hp' hq' hne hps,hj⟩)
    have hn : pulseState L.2 ⊗ₖ ω ≠ 0 := by
      intro he
      have ht := congrArg trace he
      rw [trace_kronecker,hs,hω,one_mul,trace_zero] at ht
      exact one_ne_zero ht
    obtain ⟨V,R,S,hp',hq',hne,hps,hj⟩ := hedge 1 rfl
    have heq := pulse_aux_rate_exact (U:=U) (J:=J) K hl hl' ho hp' hq' hne hps
      hj hn (hr.kronecker ha).posSemidef hk hf
    refine ⟨heq.ge,fun _ => ?_⟩
    obtain ⟨_,_,_,_,ax,ay⟩ := pulse_strip_regular h dF
    obtain ⟨ux,uy⟩ := pulse_strip_unitary h hu
    obtain ⟨_,cw⟩ := pulse_aux_regular hw₀ hw dw
    let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
    let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix κ κ ℂ)
    have he := pulse_same_trace h.right heq
    apply pulse_transfer h hp (inv_ne_zero hz) _ _ ux uy hw ax ay cw hw₀ hω K hk hi
    · rw [Prod.fst_exp];rfl
    · rw [Prod.snd_exp,he];rfl
  · exact ⟨le_of_not_ge ho,fun h' => (ho h').elim⟩

end QuantumCommon
