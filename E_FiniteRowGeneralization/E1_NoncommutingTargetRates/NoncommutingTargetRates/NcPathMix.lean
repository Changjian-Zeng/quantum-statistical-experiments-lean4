import NcChoiceBounds
import NcFloorMix
import NcDim

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}

theorem nu_sub_le (hM : 1 ≤ M) (A B : Super m D I O) :
    Nu M (A-B) ≤ Nu M A + Nu M B := by
  have hn : Nu M (-B) ≤ Nu M B := by simpa using nu_smul_le hM (-1) B
  rw [sub_eq_add_neg]
  exact (nu_add_le hM _ _).trans (add_le_add le_rfl hn)

theorem nu_real_le (hM : 1 ≤ M) (z : ℝ) (A : Super m D I O) :
    Nu M ((z:ℂ) • A) ≤ |z| * Nu M A := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using nu_smul_le hM (z:ℂ) A

theorem nu_weighted_le (hM : 1 ≤ M) {κ : Type} [Fintype κ] (p : κ → ℝ)
    (A : κ → Super m D I O) (hB : 0 ≤ B) (hp : ∑ i, |p i| ≤ H)
    (ha : ∀ i, p i ≠ 0 → Nu M (A i) ≤ B) :
    Nu M (∑ i, (p i : ℂ) • A i) ≤ H * B := by
  refine (nu_sum_le hM _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hB)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => (nu_real_le hM (p i) _).trans ?_
  by_cases hi : p i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (ha i hi) (abs_nonneg _)

theorem nu_floor_mix {ι κ : Type} [Fintype ι] [Fintype κ]
    (Q : Type) [Fintype Q] [DecidableEq Q] (u : U) (γ : ℝ)
    (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hM : 1 ≤ M) (hB : 0 ≤ B) (hq : ∑ i, |q i| ≤ 3) (hp : ∀ i, ∑ j, |p i j| ≤ 1)
    (hf : Nu M (FloorSuper m U Q R γ) ≤ H)
    (ht : ∀ i j, p i j ≠ 0 → Nu (DimCd (Fintype.card (U ⊕ Q))*M) (T i j) ≤ B) :
    Nu M (FloorMix Q u γ q p T) ≤ 3 * (H+B) := by
  rw [floor_mix_apply]
  refine nu_weighted_le hM _ _ (add_nonneg ((nu_nonneg hM _).trans hf) hB) hq ?_
  intro i _
  refine (nu_sub_le hM _ _).trans (add_le_add hf ?_)
  have hh := nu_weighted_le hM (p i) (fun j => ExtendSlots (LiftSlot Q u) (T i j))
    hB (hp i) (fun j hj => (nu_lift Q u hM _).trans (ht i j hj))
  rwa [one_mul] at hh

end NoncommutingTargetRates
