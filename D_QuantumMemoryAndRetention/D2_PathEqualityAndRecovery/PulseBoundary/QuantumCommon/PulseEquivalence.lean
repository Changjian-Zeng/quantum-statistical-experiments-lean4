import QuantumCommon.PulseProfile
import QuantumCommon.PulseJointOrder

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
variable {a : I} {i : ℂ → I} {r : ℂ → ℝ}

theorem pulse_profile_order [Nonempty ι] [Nonempty κ] [Nonempty τ]
    (hΩ : IsPreconnected Ω) (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ho : verticalStrip 0 1 ⊆ Ω)
    (hs : PulseSchedule a i r)
    (hp : PulseProfile Ω a i r P A M) (hq : PulseProfile Ω a i r Q B N)
    (hC : PulseFactor Ω C D)
    (he : ∀ z : ℂ, z.re = 1 →
      K.apply ((A z * (A z)ᴴ) ⊗ₖ (C z * (C z)ᴴ)) ≤
        (B z * (B z)ᴴ) ⊗ₖ (C z * (C z)ᴴ)) :
    pulseRate N ≤ pulseRate M ∧
    (pulseRate M ≤ pulseRate N →
      ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i) := by
  have hh : star (CFC.log (P a),CFC.log (Q a)) = (CFC.log (P a),CFC.log (Q a)) :=
    Prod.ext (IsSelfAdjoint.log (a := P a)) (IsSelfAdjoint.log (a := Q a))
  exact pulse_joint_order hΩ haxis ho hp.factor hq.factor hC hh
    (pulse_profile_tip hp hq) (pulse_profile_rows ho hs hp hq) he

theorem pulse_profile_forward [Nonempty ι] [Nonempty κ] [Nonempty τ]
    (hΩ : IsPreconnected Ω) (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ho : verticalStrip 0 1 ⊆ Ω)
    (hs : PulseSchedule a i r)
    (hp : PulseProfile Ω a i r P A M) (hq : PulseProfile Ω a i r Q B N)
    (hC : PulseFactor Ω C D)
    {S : I → Matrix τ τ ℂ}
    (hc : ∀ z : ℂ, z.re = 1 → HasMean (S a) (S (i z)) (r z) (C z * (C z)ᴴ))
    (hk : ∀ j, K.apply (P j ⊗ₖ S j) = Q j ⊗ₖ S j) :
    pulseRate N ≤ pulseRate M ∧
    (pulseRate M ≤ pulseRate N →
      ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i) := by
  apply pulse_profile_order (K:=K) hΩ haxis ho hs hp hq hC
  intro z hz
  rw [hp.edge z hz,hq.edge z hz]
  exact pulse_mean_tensor_data K (hp.pos a) (hp.pos _) (hq.pos a) (hq.pos _)
    (hc z hz) (hk a) (hk _) (hs.range z hz)

theorem pulse_profile_single [Nonempty ι] [Nonempty κ]
    (hΩ : IsPreconnected Ω) (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ho : verticalStrip 0 1 ⊆ Ω)
    (hs : PulseSchedule a i r)
    (hp : PulseProfile Ω a i r P A M) (hq : PulseProfile Ω a i r Q B N)
    (G : CPTPMap ι κ) (hg : ∀ j, G.apply (P j) = Q j) :
    pulseRate N ≤ pulseRate M := by
  refine (pulse_profile_order (K:=pulseOne G) hΩ haxis ho hs hp hq pulse_factor_const ?_).1
  intro z hz
  rw [hp.edge z hz,hq.edge z hz,conjTranspose_one,Matrix.one_mul]
  exact pulse_one_le G (pulse_mean_data G (hp.pos a) (hp.pos _) (hq.pos a) (hq.pos _)
    (hg a) (hg _) (hs.range z hz))

theorem pulse_equivalence [Nonempty ι] [Nonempty κ] [Nonempty τ]
    (hΩ : IsPreconnected Ω) (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ho : verticalStrip 0 1 ⊆ Ω)
    (hs : PulseSchedule a i r)
    (hp : PulseProfile Ω a i r P A M) (hq : PulseProfile Ω a i r Q B N)
    (hC : PulseFactor Ω C D)
    {S : I → Matrix τ τ ℂ}
    (hc : ∀ z : ℂ, z.re = 1 → HasMean (S a) (S (i z)) (r z) (C z * (C z)ᴴ))
    (hk : ∀ j, K.apply (P j ⊗ₖ S j) = Q j ⊗ₖ S j) :
    pulseRate N ≤ pulseRate M ∧
    (pulseRate M = pulseRate N ↔ ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i) := by
  obtain ⟨hle,hrec⟩ := pulse_profile_forward hΩ haxis ho hs hp hq hC hc hk
  refine ⟨hle, fun h => hrec h.le,?_⟩
  rintro ⟨_,G,hg⟩
  exact le_antisymm
    (pulse_profile_single hΩ haxis ho hs hq hp G (fun j => (hg j).2)) hle

end QuantumCommon
