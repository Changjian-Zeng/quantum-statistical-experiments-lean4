import QuantumCommon.SupportArc
import QuantumCommon.PureWords
import QuantumCommon.PeakFlat
import QuantumCommon.OrbitPhysicalClassical
import QuantumCommon.PairedSupports

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {r : ℕ} {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
  {J : Matrix (Fin d) (Fin d) ℂ} {T : Matrix (Fin a) (Fin a) ℂ}

theorem dormant_block [NeZero d] (he : IsMinProjIn (rowComm X) E)
    (hz : ∀ i, X i * E = 0) : E.rank ≤ 1 := by
  let Y : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun _ => 0
  apply peak_flat (X := Y) (fun _ => PosSemidef.zero) _ (by simp [Y])
  refine ⟨⟨fun i => by simp [Y],he.1.2⟩,he.2.1,?_⟩
  intro F hf hn hef
  have hfe : F * E = F := by
    simpa only [conjTranspose_mul,he.1.2.1.eq,hf.2.1.eq] using congrArg Matrix.conjTranspose hef
  refine he.2.2 F ⟨?_,hf.2⟩ hn hef
  intro i
  calc
    _ = F * (E * X i) := by rw [← Matrix.mul_assoc,hfe]
    _ = X i * E * F := by rw [he.1.1 i,hz,Matrix.mul_zero,Matrix.zero_mul]
    _ = X i * F := by rw [Matrix.mul_assoc,hef]

theorem pure_corner [NeZero d]
    {v : σ → Fin a → ℂ} (hx : ∀ i, (X i).PosSemidef)
    (hu : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (he : IsMinProjIn (rowComm X) E) (i : σ) (hn : X i * E ≠ 0)
    (_hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j t, L j * (X t ⊗ₖ vecProj (v t)) = (X t ⊗ₖ vecProj (v t)) * L j)
    (ht : ∀ j, L j * (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) =
          (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * L j) :
    ∃ P, arcAdmissible L E P (vecProj (v i)) := by
  obtain ⟨S,hs,hx',hf⟩ := layer_support_exists (hx i)
  have hse := layer_support_commute hs he.1.2.1 (he.1.1 i) hx' hf
  have hid := layer_idem hx' hf
  have hP : IsOrthProj (E * S) := by
    refine ⟨?_,?_⟩
    · rw [IsHermitian,conjTranspose_mul,hs.eq,he.1.2.1.eq,hse]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc E S E,← hse,← Matrix.mul_assoc,
        he.1.2.2,Matrix.mul_assoc,hid]
  refine ⟨E * S,hP,?_,by rw [← Matrix.mul_assoc,he.1.2.2],
    pure_orth_proj hu i,pure_proj_ne_zero hu i,?_⟩
  · intro hz
    apply hn
    rw [← he.1.1 i,← hx',← Matrix.mul_assoc,hz,Matrix.zero_mul]
  · intro j
    have hs' := support_joint (hx i) (pure_proj_psd v i) (hc j i) 0
    obtain ⟨hh,he',hf'⟩ := pure_layer hu i
    rw [supportPath_zero (hx i) hs hx' hf,supportPath_zero (pure_proj_psd v i) hh he' hf'] at hs'
    have h := Commute.mul_right (ht j) hs'
    rw [← mul_kronecker_mul,one_mul] at h
    exact h

end QuantumCommon
