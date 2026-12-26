import QuantumCommon.AngleClassical
import QuantumCommon.AngleBound
import QuantumCommon.Parallel

/-! A single measurement with failure equal to a preparation overlap is
optimal for every tensor length against any symmetric erasure target. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

theorem exact_trans {ι ο κ τ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ο] [DecidableEq ο] [Fintype κ] [DecidableEq κ]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {Z : τ → Matrix κ κ ℂ}
    (h : Exact X Y) (g : Exact Y Z) : Exact X Z := by
  obtain ⟨Φ, hp⟩ := h
  obtain ⟨Ψ, hq⟩ := g
  exact ⟨Ψ.comp Φ, fun i => by rw [CPTPMap.comp_apply, hp, hq]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (X : Fin 2 → Matrix ι ι ℂ) (A : Fin 2 → Matrix ι ι ℂ)
  {s t : ℝ}

theorem overlap_converse
    (hf : ∀ i, A i * (A i)ᴴ = X i) (hi : ((A 0)ᴴ * A 1).trace = ↑s)
    (n m : ℕ) (h : Exact (fun i => tensorPowerMat (X i) n) (angleWords t m)) :
    s^n ≤ t^m := by
  obtain ⟨Φ,hΦ⟩ := h
  let R := fun i => tensorPowerMat (A i) n
  have he (i : Fin 2) (w : Fin m → Fin 3) :
      Φ.apply (R i * (R i)ᴴ) w w = ↑(law (angleLaw t i) m w) := by
    dsimp [R]
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hf, hΦ i]
    unfold angleWords diagLaw
    rw [law_diag, diagonal_apply_eq]
  have hc (i : Fin 2) : Φ.apply (R i * (R i)ᴴ) 0 0 = ↑(t^m) := by
    rw [he, angle_word_shared]
  have bound := overlap_bound (R 0) (R 1) Φ 0 (t^m) (hc 0) (hc 1)
    (fun w hw => by
      rw [he, he]
      rcases angle_word_private t m w hw with h0|h1
      · exact Or.inl (by rw [h0, Complex.ofReal_zero])
      · exact Or.inr (by rw [h1, Complex.ofReal_zero]))
  simpa only [R, tensorPowerMat_conjTranspose, tensorPowerMat_mul, tensorPowerMat_trace,
    hi, ← Complex.ofReal_pow, Complex.ofReal_re] using bound

/-- No commutativity, pure source, or product-channel restriction in the converse. -/
theorem matched_erasure_iff
    (hf : ∀ i, A i * (A i)ᴴ = X i) (hi : ((A 0)ᴴ * A 1).trace = ↑s)
    (meas : Exact X (fun i => diagLaw (angleLaw s i)))
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (n m : ℕ) :
    Exact (fun i => tensorPowerMat (X i) n) (angleWords t m) ↔ s^n ≤ t^m :=
  ⟨overlap_converse X A hf hi n m,
   fun h => exact_trans (exact_power meas n) (angle_post_general hs hs' ht ht' n m h)⟩

end QuantumCommon
