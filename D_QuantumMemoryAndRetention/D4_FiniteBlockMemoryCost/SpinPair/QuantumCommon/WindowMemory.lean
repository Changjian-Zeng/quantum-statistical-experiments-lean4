import QuantumCommon.QubitWindowBound
import QuantumCommon.Memory

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

theorem spin_task_memory_iff {I G H : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] [Nonempty H] (k : ℕ) (X : I → Matrix G G ℂ)
    (Y : I → Matrix H H ℂ) (ε : I → ℝ) :
    spinTask k X Y ε ↔
      ∃ W : I → Matrix H H ℂ, ViaMemory k X W ∧ ∀ i, spinNear (W i) (Y i) (ε i) := by
  constructor
  · rintro ⟨K,hk,he⟩
    exact ⟨fun i => K.apply (X i), (memory_rank_iff _ _ _).mpr ⟨K,hk,fun _ => rfl⟩, he⟩
  · rintro ⟨W,hm,he⟩
    obtain ⟨K,hk,ha⟩ := (memory_rank_iff _ _ _).mp hm
    refine ⟨K,hk,fun i => ?_⟩
    rw [ha i]
    exact he i

theorem spin_original_memory_iff (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) (n m k : ℕ) (ε : Bool → ℝ) :
    spinOriginal X Y hx hy n m k ε ↔
      ∃ W : Bool → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
        ViaMemory k (spinPairInput X Y n) W ∧
        ∀ i, spinNear (W i) (spinPairInput X Y m i) (ε i) :=
  (spin_original_iff X Y hx hy n m k ε).trans (spin_task_memory_iff _ _ _ _)

theorem qubit_window_memory (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m k : ℕ) (d : ℝ), m ≤ n → (m:ℝ)+d=n → 1 ≤ k →
    ∀ ε : Bool → ℝ, (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
    ∀ W : Bool → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
    ViaMemory k (spinPairInput X Y n) W →
    (∀ i, spinNear (W i) (spinPairInput X Y m i) (ε i)) →
    C * min (√(n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨C,hC,h⟩ := qubit_window_bound X Y hx hy hX hY hne
  refine ⟨C,hC,?_⟩
  intro n m k d hmn hd hk ε hε hu W hm he
  exact h n m k d hmn hd hk ε hε hu
    ((spin_original_memory_iff X Y hx hy n m k ε).mpr ⟨W,hm,he⟩)

end QuantumCommon
