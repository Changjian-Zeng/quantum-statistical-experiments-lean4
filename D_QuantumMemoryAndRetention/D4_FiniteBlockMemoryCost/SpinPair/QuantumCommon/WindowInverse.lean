import QuantumCommon.WindowDiscard

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ} {n m k : ℕ}


def windowDrop (X Y : Matrix (Fin 2) (Fin 2) ℂ) (n k : ℕ) :=
  sInf {d : ℕ | d ≤ n ∧ windowOptimum X Y n (n-d) ≤ k}

theorem window_drop_attained (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hk : 1 ≤ k) :
    windowDrop X Y n k ≤ n ∧ windowOptimum X Y n (n-windowDrop X Y n k) ≤ k := by
  have h₀ := (window_attained hx hy (Nat.zero_le n)).2.1
  have hf : n ∈ {d : ℕ | d ≤ n ∧ windowOptimum X Y n (n-d) ≤ k} := by
    simp only [Set.mem_ofPred_eq, Nat.sub_self]
    exact ⟨le_rfl, h₀.trans hk⟩
  exact Nat.sInf_mem ⟨n,hf⟩

theorem window_drop_iff (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hk : 1 ≤ k) {d : ℕ} :
    windowDrop X Y n k ≤ d ↔ windowOptimum X Y n (n-d) ≤ k := by
  obtain ⟨hl,hu⟩ := window_drop_attained (n:=n) hx hy hk
  constructor
  · intro h
    exact (window_optimum_mono hx hy (Nat.sub_le_sub_left h n) (Nat.sub_le _ _)).trans hu
  intro h
  by_cases hd : d ≤ n
  · exact Nat.sInf_le (s:={j : ℕ | j ≤ n ∧ windowOptimum X Y n (n-j) ≤ k})
      (show d ∈ _ from ⟨hd,h⟩)
  exact hl.trans (le_of_not_ge hd)

theorem window_drop_protocol (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hk : 1 ≤ k) {d : ℕ} :
    windowDrop X Y n k ≤ d ↔
      spinOriginal X Y hx hy n (n-d) k (fun _ => exp (-(n:ℝ)*arcRadius X Y)) :=
  (window_drop_iff hx hy hk).trans (window_min_iff hx hy (Nat.sub_le _ _))


open Filter

theorem window_drop_lower (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ A*(windowDrop X Y n k : ℝ)^3 := by
  obtain ⟨A,hA,h⟩ := qubit_window_fixed_loss X Y hx hy hX hY hne k
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hd,hk'⟩ := window_drop_attained (n:=n) hx hy hk
  have htask := (window_min_iff hx hy (Nat.sub_le _ _)).mp hk'
  have hh := hn (Nat.sub_le _ _) le_rfl _ (fun _ => le_rfl) htask
  rwa [Nat.cast_sub hd,sub_sub_cancel] at hh

end QuantumCommon
