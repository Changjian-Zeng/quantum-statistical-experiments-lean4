import QuantumCommon.CriticalFamily

/-! Exact dimension padding by isometries and a shared trace-preserving recovery. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {τ ι ο ι' ο' : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype ι'] [DecidableEq ι'] [Fintype ο'] [DecidableEq ο']

noncomputable def padMatrix (e : ι ↪ ι') : Matrix ι' ι ℂ :=
  Matrix.of fun i j => if e j = i then 1 else 0

omit [Fintype ι] in
theorem pad_isometry (e : ι ↪ ι') : (padMatrix e)ᴴ * padMatrix e = 1 := by
  ext i j
  simp [Matrix.mul_apply,padMatrix,Matrix.one_apply,eq_comm]

noncomputable def padState (e : ι ↪ ι') (A : Matrix ι ι ℂ) : Matrix ι' ι' ℂ :=
  padMatrix e * A * (padMatrix e)ᴴ

theorem pad_channel (e : ι ↪ ι') :
    ∃ Φ : CPTPMap ι ι', ∀ A, Φ.apply A = padState e A := by
  refine ⟨{ krausLen := 1, kraus := fun _ => padMatrix e,
            trace_preserving := by simp [pad_isometry] }, ?_⟩
  intro A
  change ∑ _ : Fin 1, padMatrix e * A * (padMatrix e)ᴴ = padState e A
  simp [padState]

theorem pad_recovery [Nonempty ι] (e : ι ↪ ι') :
    ∃ Ψ : CPTPMap ι' ι, ∀ A, Ψ.apply (padState e A) = A := by
  obtain ⟨Ψ,_,hΨ⟩ := rank_lift (ο := ι) (padMatrix e) 1 (Fintype.card ι)
    (fun _ => (1 : Matrix ι ι ℂ)) Fintype.card_pos (fun _ => Matrix.rank_le_card_width _)
    (by simp [pad_isometry])
  exact ⟨Ψ,fun A => by simpa [padState] using hΨ A⟩

theorem pad_state_valid (e : ι ↪ ι') {A : Matrix ι ι ℂ} (ha : IsQuantumState A) :
    IsQuantumState (padState e A) := by
  obtain ⟨Φ,hΦ⟩ := pad_channel e
  rw [← hΦ]
  exact Φ.apply_isQuantumState ha

theorem pad_state_rank (e : ι ↪ ι') (A : Matrix ι ι ℂ) :
    (padState e A).rank = A.rank := by
  have hc : (padMatrix e)ᴴ * padState e A * padMatrix e = A := by
    unfold padState
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pad_isometry,Matrix.one_mul,
      Matrix.mul_assoc,pad_isometry,Matrix.mul_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← hc]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable [Nonempty ι] [Nonempty ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

/-- Both directions preserve the same number of input copies. -/
theorem pad_exact_iff (e : ι ↪ ι') (f : ο ↪ ο') (n : ℕ) :
    Exact (fun i => tensorPowerMat (padState e (X i)) n) (fun i => padState f (Y i)) ↔
      Exact (fun i => tensorPowerMat (X i) n) Y := by
  obtain ⟨Φ,hΦ⟩ := pad_channel e
  obtain ⟨Ψ,hΨ⟩ := pad_channel f
  obtain ⟨Γ,hΓ⟩ := pad_recovery e
  obtain ⟨Δ,hΔ⟩ := pad_recovery f
  have he : Exact X (fun i => padState e (X i)) := ⟨Φ,fun _ => hΦ _⟩
  have hf : Exact Y (fun i => padState f (Y i)) := ⟨Ψ,fun _ => hΨ _⟩
  have hge : Exact (fun i => padState e (X i)) X := ⟨Γ,fun _ => hΓ _⟩
  have hdf : Exact (fun i => padState f (Y i)) Y := ⟨Δ,fun _ => hΔ _⟩
  exact ⟨fun h => exact_trans (exact_power he n) (exact_trans h hdf),
    fun h => exact_trans (exact_power hge n) (exact_trans h hf)⟩

theorem pad_prepared_iff (e : ι ↪ ι') (f : ο ↪ ο') :
    Prepared (fun i => padState e (X i)) (fun i => padState f (Y i)) ↔ Prepared X Y :=
  exists_congr (fun n => and_congr_right (fun _ => pad_exact_iff e f n))

theorem critical_pad [Fintype τ] (h : CriticalFamily X Y) (e : ι ↪ ι') (f : ο ↪ ο') :
    ∃ (X' : τ → Matrix ι' ι' ℂ) (Y' : τ → Matrix ο' ο' ℂ), CriticalFamily X' Y' ∧
      (∀ i, (X' i).rank = (X i).rank) ∧ ∀ i, (Y' i).rank = (Y i).rank := by
  refine ⟨fun i => padState e (X i),fun i => padState f (Y i),?_,
    fun _ => pad_state_rank _ _,fun _ => pad_state_rank _ _⟩
  obtain ⟨hx,hy,hn,hall⟩ := h
  exact ⟨fun i => pad_state_valid e (hx i),fun i => pad_state_valid f (hy i),
    fun hp => hn ((pad_prepared_iff e f).mp hp),fun U hu =>
      (pad_prepared_iff (X := fun i : ↥U => X i) (Y := fun i : ↥U => Y i) e f).mpr (hall U hu)⟩

end QuantumCommon

