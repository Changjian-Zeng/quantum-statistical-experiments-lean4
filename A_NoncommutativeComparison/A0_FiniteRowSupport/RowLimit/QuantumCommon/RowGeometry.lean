import QuantumCommon.Core
import QuantumCommon.BlockRate

/-! Shared support tests and trace preservation. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- A vector lies in every row support indexed by S. Empty S imposes no condition. -/
def InCommon (X : τ → Matrix ι ι ℂ) (S : Set τ) (v : ι → ℂ) : Prop :=
  ∀ i ∈ S, v ∈ LinearMap.range (X i).mulVecLin

/-- Two intersections need not share a vector to be nonorthogonal. -/
def Crosses (X : τ → Matrix ι ι ℂ) (S T : Set τ) : Prop :=
  ∃ v w : ι → ℂ, InCommon X S v ∧ InCommon X T w ∧ star v ⬝ᵥ w ≠ 0

def SupportTests (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  (∀ i j, X i = X j → Y i = Y j) ∧
  (∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
    LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) ∧
  (∀ S T : Set τ, Crosses X S T → Crosses Y S T)

theorem kraus_inner_sum (Φ : CPTPMap ι ο) (v w : ι → ℂ) :
    (∑ k : Fin Φ.krausLen, star (Φ.kraus k *ᵥ v) ⬝ᵥ (Φ.kraus k *ᵥ w)) =
    star v ⬝ᵥ w := by
  simp_rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, Φ.trace_preserving, Matrix.one_mulVec]

/-- A single Kraus operator must preserve a nonzero pairing. -/
theorem kraus_pair (Φ : CPTPMap ι ο) {v w : ι → ℂ} (hn : star v ⬝ᵥ w ≠ 0) :
    ∃ k : Fin Φ.krausLen, star (Φ.kraus k *ᵥ v) ⬝ᵥ (Φ.kraus k *ᵥ w) ≠ 0 := by
  by_contra! h
  exact hn ((kraus_inner_sum Φ v w).symm.trans (Finset.sum_eq_zero fun k _ => h k))

/-- Once a block works, a prefix with empty output pads it to any larger input. -/
theorem pad_input {F : ℕ → ℕ → Prop} (h : BlockStable F) {n m k : ℕ}
    (hf : F n m) (hk : n ≤ k) : F k m := by
  have hp := h.add (h.empty (k-n)) hf
  rwa [Nat.sub_add_cancel hk, zero_add] at hp

/-- A finite collection of independently feasible tests admits one input length.
The channels witnessing distinct tests can differ. -/
theorem joint_length {σ : Type} [Fintype σ] {F : σ → ℕ → ℕ → Prop}
    (hs : ∀ i, BlockStable (F i)) (m : ℕ) :
    (∀ i, ∃ n : ℕ, 0 < n ∧ F i n m) ↔
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ i, F i n m := by
  constructor
  · intro h
    choose k _ hk using h
    refine ⟨Finset.univ.sup k + 1, Nat.succ_pos _, fun n hn i => pad_input (hs i) (hk i) ?_⟩
    exact (Finset.le_sup (f := k) (Finset.mem_univ i)).trans ((Nat.le_succ _).trans hn)
  · rintro ⟨N,hN,h⟩ i
    exact ⟨N,hN,h N le_rfl i⟩

end QuantumCommon
