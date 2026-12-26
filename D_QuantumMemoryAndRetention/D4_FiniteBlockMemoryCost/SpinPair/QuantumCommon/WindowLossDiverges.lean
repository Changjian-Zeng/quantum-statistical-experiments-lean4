import QuantumCommon.WindowLossQubit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real Filter Asymptotics
open scoped ComplexOrder MatrixOrder

/-- If the loss is below the cube-root scale, every eventual realization at
    the critical accuracy has a rank bound tending to infinity. -/
theorem qubit_window_rank_tendsto (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X*Y ≠ Y*X)
    (m k : ℕ → ℕ)
    (hd : (fun n : ℕ => (n:ℝ)-m n) =o[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)))
    (hs : ∀ᶠ n : ℕ in atTop, m n ≤ n ∧
      ∃ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) ∧
        spinOriginal X Y hx hy n (m n) (k n) ε) :
    Tendsto k atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [hs,qubit_window_no_small X Y hx hy hX hY hne K m hd] with n h he
  obtain ⟨hm,ε,hε,hreal⟩ := h
  exact le_of_not_gt fun hk => he hm hk.le ε hε hreal

end QuantumCommon
