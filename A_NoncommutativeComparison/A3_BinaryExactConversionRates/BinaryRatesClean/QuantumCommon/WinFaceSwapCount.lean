import QuantumCommon.WinFaceSwapChannel
import QuantumCommon.WinKrausCount

/-! The shortest Kraus length is invariant under reversible changes
of coordinates, including changes between distinct index types. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I J W D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {T : Matrix I J ℂ} {R : Matrix W D ℂ}
    {Ψ : CPTPMap I W} {Φ : CPTPMap J D}

theorem winFaceSwap_count_le (ht : Tᴴ * T = 1) (hr : R * Rᴴ = 1)
    (h : ∀ Z, Φ.apply Z = Rᴴ * Ψ.apply (T * Z * Tᴴ) * R) :
    winKrausCount Φ ≤ winKrausCount Ψ := by
  obtain ⟨U,hu,he⟩ := (winKrausCount_least Ψ).1
  obtain ⟨V,hv,hV,_⟩ := winFaceSwap_channel U ht hr
  exact (winKrausCount_least Φ).2 ⟨V,hv.trans hu,fun Z => by rw [hV,h,he]⟩

theorem winFaceSwap_count (ht : Tᴴ * T = 1) (ht' : T * Tᴴ = 1)
    (hr : R * Rᴴ = 1) (hr' : Rᴴ * R = 1)
    (h : ∀ Z, Φ.apply Z = Rᴴ * Ψ.apply (T * Z * Tᴴ) * R) :
    winKrausCount Φ = winKrausCount Ψ := by
  apply le_antisymm (winFaceSwap_count_le ht hr h)
  apply winFaceSwap_count_le (T := Tᴴ) (R := Rᴴ)
    (by rw [conjTranspose_conjTranspose,ht']) (by rw [conjTranspose_conjTranspose,hr'])
  intro Z
  rw [conjTranspose_conjTranspose,conjTranspose_conjTranspose,h,
    ← Matrix.mul_assoc T,← Matrix.mul_assoc T,ht',Matrix.one_mul,
    Matrix.mul_assoc Z,ht',Matrix.mul_one,← Matrix.mul_assoc R,
    ← Matrix.mul_assoc R,hr,Matrix.one_mul,Matrix.mul_assoc,hr,Matrix.mul_one]

end QuantumCommon
