import QuantumCommon.GapBound
import QuantumCommon.GapPinned
import QuantumCommon.GapStrict

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}

theorem memory_inequality [NeZero r] (hx : ∀ i, (X i).PosSemidef)
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m t a e : ℕ} [NeZero e] [NeZero t] [NeZero a]
      {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ} {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (Y i).PosSemidef) → shortPair Y B →
      (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ D i) →
      ∀ s : ℝ, 0 < s → s < 1 →
        let L := profileLoss (A 0) (A 1) (B 0) (B 1) n m s
        0 < k ∧ 0 ≤ L ∧ (n:ℝ) * (min s (1-s))^2 ≤ C * k^2 * (L+1)^2 := by
  obtain ⟨C,hc,h⟩ := gap_bound hA.1 hne
  refine ⟨C,hc,?_⟩
  intro k n m t a e _ _ _ Y B D hy hB hd hn hm
  exact h hB.1 (gap_pinned hx hy hd hn hA hB hm)

theorem loss_count {n m : ℕ} {f : ℝ} (hf : f < 0)
    (hl : 0 ≤ (m:ℝ)*f - (n:ℝ)*f) :
    m ≤ n ∧ (m:ℝ)*f - (n:ℝ)*f + 1 ≤ (1-f) * (((n-m:ℕ):ℝ)+1) := by
  have hm : (m:ℝ) ≤ n := le_of_mul_le_mul_right
    (show (m:ℝ) * (-f) ≤ (n:ℝ) * (-f) by linarith) (neg_pos.mpr hf)
  have h : m ≤ n := by exact_mod_cast hm
  refine ⟨h,?_⟩
  rw [Nat.cast_sub h]
  nlinarith

theorem memory_copy_loss [NeZero d] [NeZero r] (hx : ∀ i, IsQuantumState (X i))
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (X i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (k:ℝ)^2 * (((n-m:ℕ):ℝ)+1)^2 := by
  obtain ⟨C,hc,h⟩ := memory_inequality (fun i => (hx i).1) hA hne
  let f := log (commonProfile (A 0) (A 1) (1/2))
  have hf : f < 0 := Real.log_neg (gap_profile_pos (hA.1 0) (hA.1 1) (by constructor <;> norm_num))
    (short_profile_strict hx hA hne)
  have hpos : 0 < 1-f := by linarith
  refine ⟨4*C*(1-f)^2,by positivity,?_⟩
  intro k n m a _ D hd hn hm
  obtain ⟨hk,hl,hc'⟩ := h (fun i => (hx i).1) hA hd hn hm (1/2) (by norm_num) (by norm_num)
  have h' := loss_count (n := n) (m := m) hf hl
  refine ⟨hk,h'.1,?_⟩
  have ht := hc'.trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ profileLoss (A 0) (A 1) (A 0) (A 1) n m (1/2)+1)
      h'.2 2) (by positivity)
  norm_num at ht
  nlinarith [ht]

theorem memory_bounded_loss [NeZero d] [NeZero r] (hx : ∀ i, IsQuantumState (X i))
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (X i) m ⊗ₖ D i) →
      n ≤ m+b → c * Real.sqrt n ≤ (k:ℝ) := by
  obtain ⟨C,hc,h⟩ := memory_copy_loss hx hA hne
  let M := Real.sqrt C * ((b:ℝ)+1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M⁻¹,by positivity,?_⟩
  intro k n m a _ D hd hn hmem hb
  obtain ⟨_,_,hg⟩ := h hd hn hmem
  have hle : ((n-m:ℕ):ℝ) ≤ b := by exact_mod_cast (show n-m ≤ b by omega)
  rw [inv_mul_le_iff₀ hm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,hg.trans ?_⟩
  have h' := pow_le_pow_left₀ (by positivity) (add_le_add_left hle (1:ℝ)) 2
  unfold M
  rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]
  nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ C*(k:ℝ)^2)]

end QuantumCommon
