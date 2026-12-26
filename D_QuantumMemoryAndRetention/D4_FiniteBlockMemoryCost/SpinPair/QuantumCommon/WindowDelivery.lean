import QuantumCommon.WindowMinimum
import QuantumCommon.WindowLossDiverges
import QuantumCommon.WindowNonzero

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ} {n m k : ℕ}


open Filter Asymptotics

theorem window_min_iff (hx : IsQuantumState X) (hy : IsQuantumState Y) (hm : m ≤ n) :
    windowOptimum X Y n m ≤ k ↔ spinOriginal X Y hx hy n m k
      (fun _ => exp (-(n:ℝ)*arcRadius X Y)) := by
  rw [window_optimum_iff (window_nonempty hx hy hm), window_mem hx hy]
  exact ⟨And.right,fun h => ⟨window_nonzero h,h⟩⟩

theorem window_delivery_iff (hx : IsQuantumState X) (hy : IsQuantumState Y) (hm : m ≤ n) :
    windowOptimum X Y n m ≤ k ↔
      ∃ W : Bool → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
        ViaMemory k (spinPairInput X Y n) W ∧ ∀ i, spinNear (W i)
          (spinPairInput X Y m i) (exp (-(n:ℝ)*arcRadius X Y)) :=
  (window_min_iff hx hy hm).trans (spin_original_memory_iff X Y hx hy n m k _)

theorem window_min_diverges (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X)
    (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, m n ≤ n)
    (hd : (fun n : ℕ => (n:ℝ)-m n) =o[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/3))) :
    Tendsto (fun n => windowOptimum X Y n (m n)) atTop atTop := by
  apply qubit_window_rank_tendsto X Y hx hy hX hY hne m _ hd
  filter_upwards [hm] with n hn
  exact ⟨hn,_,fun _ => le_rfl,(window_attained hx hy hn).2.2⟩

end QuantumCommon
