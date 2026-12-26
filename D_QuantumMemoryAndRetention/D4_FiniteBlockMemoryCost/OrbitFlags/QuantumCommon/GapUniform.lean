import QuantumCommon.GapSelf
import QuantumCommon.GapSharp

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}

theorem gap_uniform [NeZero r]
    (hA : ∀ i, (A i).PosDef)
    (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m t : ℕ} [NeZero t] {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ},
      (∀ i, (B i).PosDef) → sharedFactor k n m A B →
      ∀ s : ℝ, 0 < s → s < 1 →
        let L := profileLoss (A 0) (A 1) (B 0) (B 1) n m s
        0 < k ∧ 0 ≤ L ∧ (n:ℝ) * (min s (1-s))^2 ≤ C * (k:ℝ)^2 * (L+1) := by
  obtain ⟨v,w,z,hv⟩ := pure_labels_exist (hA 0) (hA 1)
  obtain ⟨i,j,hz,ho⟩ := hv.2.2.2.2.2 hne
  obtain ⟨δ,hδ,hp⟩ := gap_weight_floor w z hv.2.1
  let c := δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4
  let d := |z i - z j|
  have hc : 0 < c := by
    have := norm_pos_iff.mpr ho
    unfold c
    positivity
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hz)
  refine ⟨64*512^2*16^2*(1+d)^2/(c*d^2),by positivity,?_⟩
  intro k n m t _ B hB h s hs ht
  have hi : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le,ht.le⟩
  obtain ⟨b,hb,W,hW,Φ,hk,hh⟩ := h
  let _ : NeZero b := ⟨hb.ne'⟩
  have htr := gap_word_trial Φ (hA 0) (hA 1) (hB 0) (hB 1) (hW 0) (hW 1)
    (hh 0) (hh 1) hk hv hs ht
  have hcomp := gap_compare Φ (hA 0) (hA 1) (hB 0) (hB 1) (hW 0) (hW 1)
    (hh 0) (hh 1) hi
  have hL := profile_loss_nonneg (hA 0) (hA 1) (hB 0) (hB 1) hi hcomp
  have ht' := tilted_law (hA 0) (hA 1) hv hi
  have hu (x) : δ ≤ tiltedLaw w z s (commonProfile (A 0) (A 1) s) x := by
    unfold tiltedLaw
    rw [← hv.2.2.2.2.1 s hi]
    exact hp s hi x
  have he := lt_min hs (sub_pos.mpr ht)
  have hh := gap_trial_sharp (fun i => (ht'.1 i).le) ht'.2 hv.1 hδ (hu i) (hu j)
    hz ho he hL htr ((min_le_left _ _).trans ht.le)
  exact ⟨hh.1,hL,hh.2⟩

theorem memory_uniform [NeZero r] (hx : ∀ i, (X i).PosSemidef)
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m t a e : ℕ} [NeZero e] [NeZero t] [NeZero a]
      {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ} {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (Y i).PosSemidef) → shortPair Y B →
      (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ D i) →
      ∀ s : ℝ, 0 < s → s < 1 →
        let L := profileLoss (A 0) (A 1) (B 0) (B 1) n m s
        0 < k ∧ 0 ≤ L ∧ (n:ℝ) * (min s (1-s))^2 ≤ C * (k:ℝ)^2 * (L+1) := by
  obtain ⟨C,hc,h⟩ := gap_uniform hA.1 hne
  refine ⟨C,hc,?_⟩
  intro k n m t a e _ _ _ Y B D hy hB hd hn hm
  exact h hB.1 (gap_pinned hx hy hd hn hA hB hm)

theorem memory_inverse_square [NeZero d] [NeZero r] (hx : ∀ i, IsQuantumState (X i))
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (X i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (k:ℝ)^2 * (((n-m:ℕ):ℝ)+1) := by
  obtain ⟨C,hc,h⟩ := memory_uniform (fun i => (hx i).1) hA hne
  let f := log (commonProfile (A 0) (A 1) (1/2))
  have hf : f < 0 := Real.log_neg (gap_profile_pos (hA.1 0) (hA.1 1) (by constructor <;> norm_num))
    (short_profile_strict hx hA hne)
  have hpos : 0 < 1-f := by linarith
  refine ⟨4*C*(1-f),by positivity,?_⟩
  intro k n m a _ D hd hn hm
  obtain ⟨hk,hl,hc'⟩ := h (fun i => (hx i).1) hA hd hn hm (1/2) (by norm_num) (by norm_num)
  have h' := loss_count (n := n) (m := m) hf hl
  refine ⟨hk,h'.1,?_⟩
  have ht : (m:ℝ)*f - (n:ℝ)*f + 1 ≤ (1-f) * (((n-m:ℕ):ℝ)+1) := by
    exact h'.2
  have hu := hc'.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  norm_num at hu
  nlinarith [hu]

end QuantumCommon
