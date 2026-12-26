import QuantumCommon.Unified
import QuantumCommon.RateEdges

/-! Strict positivity, one-copy feasibility and a single shared channel. -/
namespace QuantumCommon

theorem positive_ofReal_sup_iff (S : Set ℝ) :
    0 < sSup (ENNReal.ofReal '' S) ↔ ∃ r ∈ S, 0 < r := by
  constructor
  · intro hs
    by_contra! h
    apply hs.not_ge
    apply sSup_le
    rintro _ ⟨r, hr, rfl⟩
    exact le_of_eq (ENNReal.ofReal_eq_zero.mpr (h r hr))
  · rintro ⟨r, hr, hp⟩
    exact (ENNReal.ofReal_pos.mpr hp).trans_le (le_sSup ⟨r, hr, rfl⟩)

/-- Positivity is detected at some positive floor rate, even when the
supremal rate is infinite or the finite endpoint is infeasible. -/
theorem positive_iff_floor {F : ℕ → ℕ → Prop} (hs : BlockStable F) :
    0 < CatalystCenterPetz.asymptoticRateOf F ↔ ∃ r : ℝ, 0 < r ∧ EventuallyFloor F r := by
  rw [rate_eq_floor hs, positive_ofReal_sup_iff]
  exact ⟨fun ⟨r, hr, hp⟩ => ⟨r, hp, hr.2⟩, fun ⟨r, hp, hr⟩ => ⟨r, ⟨hp.le, hr⟩, hp⟩⟩

/-- A positive rate requires and suffices for one output at some positive
input length. The slope always uses a positive denominator. -/
theorem positive_iff_one {F : ℕ → ℕ → Prop} (hs : BlockStable F) :
    0 < CatalystCenterPetz.asymptoticRateOf F ↔ ∃ n : ℕ, 0 < n ∧ F n 1 := by
  rw [rate_eq_blocks hs, positive_ofReal_sup_iff]
  constructor
  · rintro ⟨_, ⟨n, m, hn, hf, rfl⟩, hp⟩
    have hm : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hp
      exact lt_irrefl _ hp
    exact ⟨n, hn, hs.down hf hm⟩
  · rintro ⟨n, hn, hf⟩
    exact ⟨_, ⟨n, 1, hn, hf, rfl⟩, by positivity⟩

/-- An output word of length one is the original target system, with the
same change of basis for all hypotheses. -/
theorem plain_one_iff {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (n : ℕ) :
    plainBlocks X Y n 1 ↔ Exact (fun i => BlockDiagMemory.tensorPowerMat (X i) n) Y := by
  let e : ο ≃ (Fin 1 → ο) :=
    ⟨fun x _ => x, fun f => f 0, fun _ => rfl,
      fun f => funext fun j => congrArg f (Subsingleton.elim 0 j)⟩
  have he (i : τ) : (BlockDiagMemory.tensorPowerMat (Y i) 1).submatrix e e = Y i := by
    ext a b
    simp [Matrix.submatrix_apply, BlockDiagMemory.tensorPowerMat_apply, e]
  have h := common_relabel_iff (Equiv.refl (Fin n → ι)) e
    (fun i => BlockDiagMemory.tensorPowerMat (X i) n)
    (fun i => BlockDiagMemory.tensorPowerMat (Y i) 1)
  simp only [he] at h
  exact h

/-- A copy available for free can be appended at every input length,
arbitrarily many times. No division by zero is involved. -/
theorem all_blocks_of_zero_one {F : ℕ → ℕ → Prop} (hs : BlockStable F)
    (hfree : F 0 1) (n m : ℕ) : F n m := by
  induction m with
  | zero => exact hs.empty n
  | succ m ih => exact hs.add ih hfree

theorem rate_top_of_zero_one {F : ℕ → ℕ → Prop} (hs : BlockStable F)
    (hfree : F 0 1) : CatalystCenterPetz.asymptoticRateOf F = ⊤ := by
  have h : F = fun _ _ => True := by
    funext n m
    exact propext ⟨fun _ => trivial, fun _ => all_blocks_of_zero_one hs hfree n m⟩
  rw [h]
  exact unrestricted_rate_top

end QuantumCommon

