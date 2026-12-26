import QuantumCommon.GapUniform

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}

theorem rank_profile_loss [NeZero r] (hx : ∀ i, (X i).PosSemidef)
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n m t a e : ℕ} [NeZero e] [NeZero t] [NeZero a]
      {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ} {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (Y i).PosSemidef) → shortPair Y B →
      (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ D i) →
      ∀ s : ℝ, 0 < s → s < 1 →
        let L := profileLoss (A 0) (A 1) (B 0) (B 1) n m s
        0 < k ∧ 0 ≤ L ∧ c * n * (min s (1-s))^2 / (k:ℝ)^2 - 1 ≤ L := by
  obtain ⟨C,hc,h⟩ := memory_uniform hx hA hne
  refine ⟨C⁻¹,by positivity,?_⟩
  intro k n m t a e _ _ _ Y B D hy hB hd hn hm s hs ht
  obtain ⟨hk,hL,hg⟩ := h hy hB hd hn ((memory_rank_iff _ _ _).mpr hm) s hs ht
  refine ⟨hk,hL,?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < (k:ℝ)^2),
    mul_assoc C⁻¹,inv_mul_le_iff₀ hc]
  exact hg.trans_eq (by ring)

theorem rank_rate_bound [NeZero r] (hx : ∀ i, (X i).PosSemidef)
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n m t a e : ℕ} [NeZero e] [NeZero t] [NeZero a]
      {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ} {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (Y i).PosSemidef) → shortPair Y B →
      (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ D i) →
      ∀ s : ℝ, 0 < s → s < 1 →
        let f := log (commonProfile (A 0) (A 1) s)
        let g := log (commonProfile (B 0) (B 1) s)
        g < 0 →
        (m:ℝ) ≤ (n:ℝ) * (f/g - c * (min s (1-s))^2 / ((k:ℝ)^2 * (-g))) + 1/(-g) := by
  obtain ⟨c,hc,h⟩ := rank_profile_loss hx hA hne
  refine ⟨c,hc,?_⟩
  intro k n m t a e _ _ _ Y B D hy hB hd hn hm s hs ht f g hg
  obtain ⟨hk,_,hl⟩ := h hy hB hd hn hm s hs ht
  change c * n * (min s (1-s))^2 / (k:ℝ)^2 - 1 ≤ (m:ℝ)*g - (n:ℝ)*f at hl
  have hg' := neg_pos.mpr hg
  apply le_of_mul_le_mul_right _ hg'
  have heq : ((n:ℝ) * (f/g - c * (min s (1-s))^2 / ((k:ℝ)^2 * (-g))) + 1/(-g)) * (-g) =
      -(n:ℝ)*f - c * n * (min s (1-s))^2 / (k:ℝ)^2 + 1 := by
    have hg0 := hg.ne
    field_simp
    ring
  rw [heq]
  linarith

theorem memory_loss_bound [NeZero d] [NeZero r] (hx : ∀ i, IsQuantumState (X i))
    (hA : shortPair X A) (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (X i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ c * n / (k:ℝ)^2 ≤ (n:ℝ) - m + 1 ∧
      Real.sqrt (c * n / ((n:ℝ) - m + 1)) ≤ k := by
  obtain ⟨C,hc,h⟩ := memory_inverse_square hx hA hne
  refine ⟨C⁻¹,by positivity,?_⟩
  intro k n m a _ D hd hn hm
  obtain ⟨hk,hl,hg⟩ := h hd hn hm
  rw [Nat.cast_sub hl] at hg
  have ht : 0 < (n:ℝ) - m + 1 := by
    have hl' : (m:ℝ) ≤ n := by exact_mod_cast hl
    linarith
  refine ⟨hk,hl,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)^2),inv_mul_le_iff₀ hc]
    exact hg.trans_eq (by ring)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _,?_⟩
    rw [div_le_iff₀ ht,inv_mul_le_iff₀ hc]
    exact hg.trans_eq (by ring)

end QuantumCommon
