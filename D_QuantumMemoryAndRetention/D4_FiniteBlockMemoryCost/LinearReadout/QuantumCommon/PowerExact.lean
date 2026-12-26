import QuantumCommon.PowerUpper
import QuantumCommon.PowerLower
import QuantumCommon.PolarBound
import QuantumCommon.LoopSupport
import QuantumCommon.OrbitPhysicalClassical

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- Positive powers alternate between 8 and 4 despite all support
words being nonzero. Zero copies are handled separately. -/
theorem power_loop_iff (n k : ℕ) :
    ViaMemory k (fun i => tensorPowerMat (loopX i) n) (fun i => tensorPowerMat (loopX i) n)
    ↔ (if n = 0 then 1 else if Even n then 4 else 8) ≤ k := by
  by_cases hz : n = 0
  · subst n
    rw [ite_eq_left rfl]
    refine ⟨fun h => rankExact_one_le ((memory_rank_iff _ _ _).mp h), ?_⟩
    intro hk
    apply memory_mono hk
    simpa only [Nat.choose_zero_right] using
      viaMemory_power_bound loopX (fun i => (loopX_psd i).isHermitian) 0
  rw [ite_eq_right hz]
  refine ⟨power_lower (Nat.pos_of_ne_zero hz),?_⟩
  split
  · rename_i he
    exact fun h => memory_mono h (power_even_upper he)
  · rename_i he
    exact fun h => memory_mono h (power_odd_upper (Nat.not_even_iff_odd.mp he))

theorem loop_every_word :
    QuantumCat.IsPairwiseNonOrthogonal loopX ∧
    (∀ l : List (Fin 4), (l.map loopX).prod ≠ 0) ∧
    (∀ l : List (Fin 4), supportWord loopX loopX_psd l 0 ≠ 0) :=
  ⟨loopX_nonorthogonal,loopX_all_words,loop_support_word_ne⟩

end QuantumCommon
