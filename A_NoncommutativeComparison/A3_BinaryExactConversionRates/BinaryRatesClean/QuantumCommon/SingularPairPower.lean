import QuantumCommon.SingularPairProfile

/-! Tensor powers have the same optimizing profile parameter as the
original pair. This includes the empty tensor and singular inputs. -/
namespace QuantumCommon
open Matrix QCert
open scoped Kronecker ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}

theorem profile_unit {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (1 : Sq Unit) 1 s = 1 := by
  have h : ∀ _ : Unit, (0:ℝ) ≤ 1 := fun _ => zero_le_one
  have e : (1 : Sq Unit) = 1 * diagonal (fun _ : Unit => ((1:ℝ) : ℂ)) * (1 : Sq Unit)ᴴ := by simp
  rw [profile_eq (show IsUnit (1 : Sq Unit) from isUnit_one) h h e e hs]
  simp [pressure, sharedWeight, sharedRatio, colMass]

theorem profile_tpow (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (tpow A n) (tpow B n) s = commonProfile A B s ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact profile_unit hs
  | succ n ih =>
    change commonProfile (A ⊗ₖ tpow A n) (B ⊗ₖ tpow B n) s = _
    rw [profile_tensor ha hb (tpow_psd ha n) (tpow_psd hb n) hs, ih, pow_succ']

theorem root_tpow (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ) :
    commonRoot (tpow A n) (tpow B n) = commonRoot A B ^ n := by
  apply (profile_min (tpow_psd ha n) (tpow_psd hb n)).unique
  have h := profile_min ha hb
  constructor
  · obtain ⟨s,hs,he⟩ := h.1
    exact ⟨s,hs,(profile_tpow ha hb n hs).trans (congrArg (· ^ n) he)⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [profile_tpow ha hb n hs]
    exact pow_le_pow_left₀ (psd_root_nn ha hb) (h.2 ⟨s,hs,rfl⟩) n

end QuantumCommon
