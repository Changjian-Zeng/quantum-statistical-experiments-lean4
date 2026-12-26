import QuantumCommon.SpinPairDecision

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

theorem window_nonzero {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    {hx : IsQuantumState X} {hy : IsQuantumState Y} {n m k : ℕ} {ε : Bool → ℝ}
    (h : spinOriginal X Y hx hy n m k ε) : 1 ≤ k := by
  obtain ⟨K,hk,_⟩ := h
  by_contra h₀
  have hz (j : Fin K.krausLen) : K.kraus j = 0 := by
    have hh : (K.kraus j).rank = 0 := by have := hk j; omega
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hh
    ext i l
    have hi := congrFun (DFunLike.congr_fun hh (Pi.single l (1:ℂ))) i
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      LinearMap.zero_apply, Pi.zero_apply, Matrix.zero_apply] using hi
  have he := K.trace_preserving
  simp [hz] at he

end QuantumCommon
