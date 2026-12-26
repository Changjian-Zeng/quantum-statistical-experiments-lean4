import QuantumCommon.PulseFactor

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
variable {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix κ κ ℂ} {C : ℂ → Matrix τ τ ℂ}
  {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}

set_option maxHeartbeats 950000 in
theorem pulse_joint_order [Nonempty ι] [Nonempty κ] [Nonempty τ]
    (hΩ : IsPreconnected Ω) (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ho : verticalStrip 0 1 ⊆ Ω)
    (hA : PulseFactor Ω A M) (hB : PulseFactor Ω B N)
    (hC : PulseFactor Ω C D)
    (hh : star H = H)
    (htip : ∃ R : ℝ → PulseSpace ι κ, AnalyticAt ℝ R 0 ∧ ∀ᶠ t : ℝ in atTop,
      pulseBaseline H (fun z => (A z,B z)) (t*Complex.I) = R (Real.exp (-Real.pi*t/2)))
    (hp : pulsePresented Ω H (pulseBaseline H (fun z => (A z,B z))) P Q)
    (he : ∀ z : ℂ, z.re = 1 →
      K.apply ((A z * (A z)ᴴ) ⊗ₖ (C z * (C z)ᴴ)) ≤
        (B z * (B z)ᴴ) ⊗ₖ (C z * (C z)ᴴ)) :
    pulseRate N ≤ pulseRate M ∧
    (pulseRate M ≤ pulseRate N →
      ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i) := by
  let F := fun z => (A z,B z)
  have hf : AnalyticOnNhd ℂ F Ω := fun z hz =>
    (hA.regular.analytic z hz).prod (hB.regular.analytic z hz)
  have hf₀ : F 0 = 1 := Prod.ext hA.origin hB.origin
  have df : HasDerivAt F ((2:ℂ)⁻¹ • (M,N)) 0 := hA.slope.prodMk hB.slope
  have hfu (t : ℝ) : star (F (t*Complex.I)) * F (t*Complex.I) = 1 :=
    Prod.ext (hA.unit t) (hB.unit t)
  have h := pulse_outer_strip hh hΩ haxis hf hf₀ df hfu htip
  obtain ⟨hd,hw₀,dw,hw⟩ := pulse_aux_gauge hC.origin hC.slope hC.unit
  obtain ⟨ha,hω,_⟩ := pulse_normalized hd
  have hm : star M = M := congrArg Prod.fst h.right
  have hn : star N = N := congrArg Prod.snd h.right
  obtain ⟨J,hJ,hj⟩ := hB.reverse hn
  obtain ⟨E,hE,he'⟩ := hC.reverse hd
  refine pulse_order (K:=K) (L:=(M,N)) (F:=pulseBaseline H F)
    (P:=P) (Q:=Q) (Ω:=Ω) (Λ:=Ω) (H:=H) (X:=pulseAux M A) (Y:=pulseAux N B)
    (W:=pulseAux D C) (ω:=pulseState D)
    (U:=fun z => pulseNormalize M (A z) z ⊗ₖ pulseNormalize D (C z) z)
    (J:=fun z => J z ⊗ₖ E z) h (pulse_outer_deriv H hf₀ df) (pulse_outer_unitary hh hfu)
    hw hw₀ dw ha hω hΩ haxis ho
    ((hA.regular.normalize hm).tensor (hC.regular.normalize hd))
    (hJ.tensor hE) (fun _ => rfl) ?_ ?_ hp
  · intro t
    rw [conjTranspose_kronecker,hB.unit_inv hj t,hC.unit_inv he' t]
  intro z hz
  have hz' : z ∈ verticalClosedStrip 0 1 := by simp [verticalClosedStrip,hz]
  obtain ⟨hb,hs⟩ := pulse_gauge_scale K hd (A z) (B z) (C z) (he z hz)
  refine ⟨pulseNormalize N (B z) z ⊗ₖ pulseNormalize D (C z) z,
    (trace (exp D))⁻¹ • ((A z * (A z)ᴴ) ⊗ₖ (C z * (C z)ᴴ)),
    (trace (exp D))⁻¹ • ((B z * (B z)ᴴ) ⊗ₖ (C z * (C z)ᴴ)),pulse_gauge_image hm hd (A z) (C z) hz,
    pulse_gauge_image hn hd (B z) (C z) hz,hb,hs,?_⟩
  rw [← mul_kronecker_mul,hj z hz',he' z hz',one_kronecker_one]

end QuantumCommon
