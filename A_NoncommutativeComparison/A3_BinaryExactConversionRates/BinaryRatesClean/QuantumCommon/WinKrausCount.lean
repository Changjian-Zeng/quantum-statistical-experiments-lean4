import QuantumCommon.WinPsi

/-! Minimal size of an equivalent finite Kraus family. The channel is
fixed as a map on all matrices, independently of its chosen presentation. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
set_option maxHeartbeats 1100000

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

theorem winKraus_pos [Nonempty I] (Ψ : CPTPMap I W) : 0 < Ψ.krausLen := by
  by_contra! h
  have hz : Ψ.krausLen = 0 := Nat.eq_zero_of_le_zero h
  have : IsEmpty (Fin Ψ.krausLen) := by rw [hz]; infer_instance
  have he := Ψ.trace_preserving
  obtain ⟨i⟩ := ‹Nonempty I›
  have h₀ := congrArg (fun M : Sq I => M i i) he
  simp at h₀

def WinKrausSize (Ψ : CPTPMap I W) (k : ℕ) : Prop :=
  ∃ Φ : CPTPMap I W, Φ.krausLen = k ∧ ∀ Z, Φ.apply Z = Ψ.apply Z

theorem winKraus_exists (Ψ : CPTPMap I W) : ∃ k, WinKrausSize Ψ k :=
  ⟨_,Ψ,rfl,fun _ => rfl⟩

def winKrausCount (Ψ : CPTPMap I W) : ℕ := by
  classical
  exact Nat.find (winKraus_exists Ψ)

theorem winKrausCount_least (Ψ : CPTPMap I W) :
    IsLeast {k | WinKrausSize Ψ k} (winKrausCount Ψ) := by
  classical
  exact ⟨Nat.find_spec (winKraus_exists Ψ),fun _ hk => Nat.find_min' (winKraus_exists Ψ) hk⟩

theorem winKrausCount_pos [Nonempty I] (Ψ : CPTPMap I W) : 0 < winKrausCount Ψ := by
  obtain ⟨Φ,hΦ,_⟩ := (winKrausCount_least Ψ).1
  exact hΦ ▸ winKraus_pos Φ

theorem winKrausCount_le (Ψ : CPTPMap I W) :
    winKrausCount Ψ ≤ min (Fintype.card (I × W)) Ψ.krausLen := by
  obtain ⟨Φ,hΦ,he⟩ := kraus_of_choi_psd Ψ.toLinearMap Ψ.apply_trace
    (channel_choi_psd _ (kraus_channel Ψ))
  exact le_min ((winKrausCount_least Ψ).2 ⟨Φ,hΦ,he⟩)
    ((winKrausCount_least Ψ).2 ⟨Ψ,rfl,fun _ => rfl⟩)

theorem winKrausCount_eq {Ψ Φ : CPTPMap I W} (h : ∀ Z, Φ.apply Z = Ψ.apply Z) :
    winKrausCount Φ = winKrausCount Ψ := by
  obtain ⟨T,ht,hte⟩ := (winKrausCount_least Ψ).1
  obtain ⟨U,hu,hue⟩ := (winKrausCount_least Φ).1
  exact le_antisymm ((winKrausCount_least Φ).2 ⟨T,ht,fun Z => (hte Z).trans (h Z).symm⟩)
    ((winKrausCount_least Ψ).2 ⟨U,hu,fun Z => (hue Z).trans (h Z)⟩)

end QuantumCommon
