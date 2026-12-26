import QuantumCommon.LinearTask
import QuantumCommon.LinearMonotone
import QuantumCommon.TaskLog

/-! Uniform copy bounds for finite-output experiments. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {F : Type} [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ}

/-- One source parameter suffices for all memory sizes and all task families. -/
def linearComparison (P Q : Matrix F F ℂ) (η : ℝ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)]
    (X Y : (t : T) → Z t → ℝ) (n : ℕ),
    cpCopies P Q d X Y n → cpCopies P Q 2 X Y (n + linearCopies d η)

theorem linear_power
    (mix : ∀ {d : ℕ}, 0 < d → ∀ {U V : Matrix (Fin d) (Fin d) ℂ},
      U.PosSemidef → V.PosSemidef → ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ,
      ∃ w, linearReadout U V K w)
    (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hx : ∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0) (hy : ∃ v, P *ᵥ v = 0 ∧ Q *ᵥ v ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ linearComparison P Q η := by
  obtain ⟨η,hη,hη',h⟩ := linear_test hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro d hd T Z inst X Y n hn
  obtain ⟨E,he,hs,h₁,h₀,hf,hg⟩ := h d hd
  rw [cp_copies_eq] at hn ⊢
  have : ∀ t, Nonempty (Z t) := task_nonempty (tensorPowerMat_isQuantumState hp n) hd hn
  apply task_join
  exact linear_task hd (mix hd) (tensorPowerMat_isQuantumState hp n)
    (tensorPowerMat_isQuantumState hq n) (tensorPowerMat_isQuantumState hp _)
    (tensorPowerMat_isQuantumState hq _) E he hs h₁ h₀ hf hg hn

theorem cp_linear_gap
    (mix : ∀ {d : ℕ}, 0 < d → ∀ {U V : Matrix (Fin d) (Fin d) ℂ},
      U.PosSemidef → V.PosSemidef → ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ,
      ∃ w, linearReadout U V K w)
    (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      (∃ n, cpCopies P Q d X Y n) →
      ∃ a b : ℕ, IsLeast {n | cpCopies P Q d X Y n} a ∧
        IsLeast {n | cpCopies P Q 2 X Y n} b ∧
        a ≤ b ∧ b ≤ a + linearCopies d η := by
  obtain ⟨hx,hy⟩ := (decision_incomparable hp hq).mp ⟨hPQ,hQP⟩
  obtain ⟨η,hη,hη',hc⟩ := linear_power mix hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro d hd T Z inst X Y h
  exact record_minimum h (fun _ => cp_copies_mono (by norm_num) hd)
    (hc d (by omega) T Z X Y)

theorem linear_log
    (mix : ∀ {d : ℕ}, 0 < d → ∀ {U V : Matrix (Fin d) (Fin d) ℂ},
      U.PosSemidef → V.PosSemidef → ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ,
      ∃ w, linearReadout U V K w)
    (hp : IsQuantumState P) (hq : IsQuantumState Q)
    (hPQ : ¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hQP : ¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ n : ℕ,
      ∀ (T : Type) (Z : T → Type) [∀ t, Fintype (Z t)] (X Y : (t : T) → Z t → ℝ),
      individualCopies P Q X Y n →
      cpCopies P Q 2 X Y (n + linearCopies ((Fintype.card F ^ 2 + n - 1).choose n) η) ∧
      cpCopies P Q 2 X Y (n +
        ⌈(Real.log 12424 + (Fintype.card F : ℝ)^2 * Real.log ((n:ℝ)+1))/(-Real.log η)⌉₊) := by
  obtain ⟨hx,hy⟩ := (decision_incomparable hp hq).mp ⟨hPQ,hQP⟩
  obtain ⟨η,hη,hη',hc⟩ := linear_power mix hp hq hx hy
  refine ⟨η,hη,hη',?_⟩
  intro n T Z inst X Y h
  have h₁ := task_symmetric hp.1 hq.1 n h
  have hd := task_count_pos hp n
  refine ⟨hc _ hd T Z X Y n h₁,?_⟩
  rw [← linear_log_size F n η]
  exact hc _ (by positivity) T Z X Y n (cp_copies_mono hd (task_span F n) h₁)

end QuantumCommon
