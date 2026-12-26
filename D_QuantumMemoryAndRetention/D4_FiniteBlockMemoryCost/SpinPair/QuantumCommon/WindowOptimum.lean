import QuantumCommon.WindowMemory

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ} {n m k : ℕ}


def windowSet (X Y : Matrix (Fin 2) (Fin 2) ℂ) (n m : ℕ) : Set ℕ :=
  { k | 1 ≤ k ∧ ∃ W : Bool → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
    ViaMemory k (spinPairInput X Y n) W ∧
      ∀ i, spinNear (W i) (spinPairInput X Y m i) (exp (-(n:ℝ)*arcRadius X Y)) }

def windowOptimum (X Y : Matrix (Fin 2) (Fin 2) ℂ) (n m : ℕ) :=
  sInf (windowSet X Y n m)

theorem window_mem (hx : IsQuantumState X) (hy : IsQuantumState Y) :
    k ∈ windowSet X Y n m ↔ 1 ≤ k ∧
      spinOriginal X Y hx hy n m k (fun _ => exp (-(n:ℝ)*arcRadius X Y)) :=
  and_congr_right fun _ => (spin_original_memory_iff X Y hx hy n m k _).symm

theorem window_optimum_mem (h : (windowSet X Y n m).Nonempty) :
    windowOptimum X Y n m ∈ windowSet X Y n m :=
  Nat.sInf_mem h

theorem window_optimum_iff (h : (windowSet X Y n m).Nonempty) :
    windowOptimum X Y n m ≤ k ↔ k ∈ windowSet X Y n m := by
  constructor
  · intro hk
    obtain ⟨hp,W,hW,he⟩ := window_optimum_mem h
    exact ⟨hp.trans hk,W,memory_mono hk hW,he⟩
  exact fun hk => Nat.sInf_le hk

theorem window_min_lower (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (d : ℝ), m ≤ n → (m:ℝ)+d=n →
      (windowSet X Y n m).Nonempty →
      C * min (√(n/(1+d))) (n/(1+d)^3) ≤ (windowOptimum X Y n m:ℝ) := by
  obtain ⟨C,hC,h⟩ := qubit_window_bound X Y hx hy hX hY hne
  refine ⟨C,hC,?_⟩
  intro n m d hm hd hf
  obtain ⟨hk,hk'⟩ := (window_mem hx hy).mp (window_optimum_mem hf)
  exact h n m _ d hm hd hk _ (fun _ => (exp_pos _).le) (fun _ => le_rfl) hk'

end QuantumCommon
