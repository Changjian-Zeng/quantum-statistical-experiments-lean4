import QuantumCommon.LossFree
import QuantumCommon.GapRate

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {m n r t : ℕ} {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}
    {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}

def listBound (k n m : ℕ) (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ)
    (B : Fin 2 → Matrix (Fin t) (Fin t) ℂ) : Prop :=
  ∃ (v : Fin r → Fin r → ℂ) (w z : Fin r → ℝ), pureLabels (A 0) (A 1) v w z ∧
    ∀ s : ℝ, 0 < s → s < 1 →
      let p := tiltedLaw w z s (commonProfile (A 0) (A 1) s)
      let L := profileLoss (A 0) (A 1) (B 0) (B 1) n m s
      (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ 0 ≤ L ∧
        trial k (@gapWord (Fin r) n v) (@gapWordWeight (Fin r) n p)
          (@gapWordSlope (Fin r) n z) (min s (1-s)) L

theorem gap_list_bound [NeZero r] [NeZero t]
    (ha : ∀ i, (A i).PosDef) (hb : ∀ i, (B i).PosDef)
    (h : sharedFactor k n m A B) : listBound k n m A B := by
  obtain ⟨v,w,z,hv⟩ := pure_labels_exist (ha 0) (ha 1)
  refine ⟨v,w,z,hv,fun s hs ht => ?_⟩
  obtain ⟨b,hb',W,hw,Φ,hk,hh⟩ := h
  let _ : NeZero b := ⟨hb'.ne'⟩
  have hi : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le,ht.le⟩
  have hp := tilted_law (ha 0) (ha 1) hv hi
  have hc := gap_compare Φ (ha 0) (ha 1) (hb 0) (hb 1) (hw 0) (hw 1) (hh 0) (hh 1) hi
  exact ⟨hp.1,hp.2,profile_loss_nonneg (ha 0) (ha 1) (hb 0) (hb 1) hi hc,
    gap_word_trial Φ (ha 0) (ha 1) (hb 0) (hb 1) (hw 0) (hw 1) (hh 0) (hh 1) hk hv hs ht⟩

variable {e : ℕ} [NeZero e] [NeZero a]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

theorem memory_list_bound
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hc : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x)
    (ht : ∃ y, y ≠ 0 ∧ ∀ i, ∃ z, Y i *ᵥ z = y)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
      ∃ (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ)
        (B : Fin 2 → Matrix (Fin s) (Fin s) ℂ),
      shortPair X A ∧ shortPair Y B ∧ sharedFactor k n m A B ∧ listBound k n m A B ∧
      ∀ i, (A i).trace.re ^ n ≤ (B i).trace.re ^ m := by
  obtain ⟨r,t,hr,ht',A,B,ha,hb,hu,htr⟩ := memory_short_pair hx hy hd hn hc ht h
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero t := ⟨ht'.ne'⟩
  exact ⟨r,t,hr,ht',A,B,ha,hb,hu,gap_list_bound ha.1 hb.1 hu,htr⟩

theorem memory_list_bound_of_input
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hc : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x) (hm : 0 < m)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
      ∃ (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ)
        (B : Fin 2 → Matrix (Fin s) (Fin s) ℂ),
      shortPair X A ∧ shortPair Y B ∧ sharedFactor k n m A B ∧ listBound k n m A B ∧
      ∀ i, (A i).trace.re ^ n ≤ (B i).trace.re ^ m := by
  obtain ⟨Φ,_,he⟩ := (memory_rank_iff _ _ _).mp h
  exact memory_list_bound hx hy hd hn hc (exact_common_range hx hy hd hn hc hm ⟨Φ,he⟩) h

end QuantumCommon
