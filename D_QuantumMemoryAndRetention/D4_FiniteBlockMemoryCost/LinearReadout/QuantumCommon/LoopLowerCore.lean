import QuantumCommon.LoopData

/-! A commuting branch acts by one scalar on the space spanned by all
four frames. The joint rank bound is read from the full stack. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

private theorem loop_pauli_scalar {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : B * loopFlip = loopFlip * B) (hz : B * loopSign = loopSign * B) :
    ∃ c : ℂ, B = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have he := congrArg (fun M => M 0 1) hx
  have h01 := congrArg (fun M => M 0 1) hz
  have h10 := congrArg (fun M => M 1 0) hz
  simp [Matrix.mul_apply, loopFlip, loopSign, Fin.sum_univ_two] at he h01 h10
  have aux (z : ℂ) (h : -z = z) : z = 0 := by
    have h' : (2 : ℂ) * z = 0 := by
      rw [two_mul]
      calc
        _ = -z + z := by rw [h]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have h1 : B 0 1 = 0 := aux _ h01
  have h2 : B 1 0 = 0 := aux _ h10.symm
  refine ⟨B 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he, h1, h2]

private theorem loop_identify (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j, i ≠ j → B i * loopU i j = loopU i j * B j) :
    ∃ c : ℂ, ∀ i, B i = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have he (i) : B i = B 0 := by
    by_cases hi : i = 0
    · rw [hi]
    have hu : loopU i 0 = 1 := by fin_cases i <;> simp [loopU]
    simpa only [hu, Matrix.mul_one, Matrix.one_mul] using h i 0 hi
  have hx := h 1 2 (by decide)
  have hz := h 1 3 (by decide)
  rw [he 1, he 2, show loopU 1 2 = loopFlip by simp [loopU]] at hx
  rw [he 1, he 3, show loopU 1 3 = loopSign by simp [loopU]] at hz
  obtain ⟨c, hc⟩ := loop_pauli_scalar hx hz
  exact ⟨c, fun i => (he i).trans hc⟩

private theorem loop_frame_scalar
    (hg : ∀ i j, (loopV i)ᴴ * loopV j =
      if i = j then (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else loopU i j)
    {K : Matrix (Fin 12) (Fin 12) ℂ} (hk : K.IsHermitian)
    (hc : ∀ i, K * loopX i = loopX i * K) :
    ∃ c : ℂ, K * loopStack = c • loopStack := by
  let B := fun i => (loopV i)ᴴ * K * loopV i
  have hcom (i) : K * (loopV i * (loopV i)ᴴ) = (loopV i * (loopV i)ᴴ) * K := by
    have h := hc i
    rw [loopX, Matrix.mul_smul, Matrix.smul_mul] at h
    exact smul_right_injective _ (inv_ne_zero (by norm_num : (6 : ℂ) ≠ 0)) h
  have hr (i) : (3 : ℂ) • (K * loopV i) = loopV i * B i := by
    calc
      _ = (K * loopV i) * ((loopV i)ᴴ * loopV i) := by
        rw [hg, ite_eq_left rfl, Matrix.mul_smul, Matrix.mul_one]
      _ = K * (loopV i * (loopV i)ᴴ) * loopV i := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcom]; simp only [B, Matrix.mul_assoc]
  have hl (i) : (3 : ℂ) • ((loopV i)ᴴ * K) = B i * (loopV i)ᴴ := by
    have hb : (B i)ᴴ = B i := by
      simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, hk.eq, Matrix.mul_assoc]
    simpa [conjTranspose_mul, hk.eq, hb] using congrArg Matrix.conjTranspose (hr i)
  have hu (i j) (hn : i ≠ j) : B i * loopU i j = loopU i j * B j := by
    have hij : (loopV i)ᴴ * loopV j = loopU i j := by rw [hg, ite_eq_right hn]
    rw [← hij, ← Matrix.mul_assoc, ← hl, Matrix.mul_assoc (loopV i)ᴴ, ← hr,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  obtain ⟨c, h⟩ := loop_identify B hu
  have hcol (i) : K * loopV i = ((3 : ℂ)⁻¹ * c) • loopV i := by
    have hf := hr i
    rw [h, Matrix.mul_smul, Matrix.mul_one] at hf
    simpa only [inv_smul_smul₀ (by norm_num : (3 : ℂ) ≠ 0), mul_smul] using
      congrArg (fun M => (3 : ℂ)⁻¹ • M) hf
  refine ⟨(3 : ℂ)⁻¹ * c, ?_⟩
  ext x z
  exact congrArg (fun M => M x z.2) (hcol z.1)

theorem loop_lower_of {k : ℕ}
    (hg : ∀ i j, (loopV i)ᴴ * loopV j =
      if i = j then (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else loopU i j)
    (hi : Function.Injective loopStack.mulVec)
    (h : ViaMemory k loopX loopX) : 8 ≤ k := by
  have hp (i) : (loopX i).PosSemidef := by
    exact (posSemidef_self_mul_conjTranspose (loopV i)).smul
      (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (6 : ℂ)⁻¹)
  obtain ⟨r, K, hs, hr, hh, _, hc⟩ := memory_projections loopX hp h
  have hsne : loopStack ≠ 0 := by
    intro hz
    have h1 : (1 : Fin 4 × Fin 2 → ℂ) = 0 := hi (by rw [hz, zero_mulVec, zero_mulVec])
    exact one_ne_zero h1
  obtain ⟨j, hj⟩ : ∃ j, K j * loopStack ≠ 0 := by
    by_contra! hz
    apply hsne
    calc
      _ = (∑ j, K j) * loopStack := by rw [hs, Matrix.one_mul]
      _ = 0 := by rw [Matrix.sum_mul]; exact Finset.sum_eq_zero fun j _ => hz j
  obtain ⟨c, hc'⟩ := loop_frame_scalar hg (hh j) (hc j)
  have hn : c ≠ 0 := by
    intro hzero
    exact hj (hc'.trans (by rw [hzero, zero_smul]))
  have hinj : Function.Injective (K j * loopStack).mulVecLin := by
    intro x y he
    rw [mulVecLin_apply, mulVecLin_apply, hc', smul_mulVec, smul_mulVec] at he
    exact hi (smul_right_injective _ hn he)
  have h8 : (K j * loopStack).rank = 8 := by
    change Module.finrank ℂ (LinearMap.range (K j * loopStack).mulVecLin) = 8
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  exact h8.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (hr j))

end QuantumCommon
