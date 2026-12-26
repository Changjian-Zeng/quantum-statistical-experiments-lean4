import QuantumCommon.ChoiSDP
import QuantumCommon.WinPolyAccess

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- The dual contraction of a Choi matrix, with reversed input indices. -/
def winDual (C : Sq (I × G)) (M : Sq G) : Sq I :=
  Matrix.of fun i j => (M * linearOfChoi C (Matrix.single j i 1)).trace

theorem winDual_eq (T : CPTPMap I G) (M : Sq G) :
    winDual (choiOnPairs T.toLinearMap) M = meanDualApply T M := by
  have h (A : Sq I) (i j : I) : (A * Matrix.single j i (1:ℂ)).trace = A i j := by
    simp [Matrix.trace,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite]
  ext i j : 1
  rw [← h (meanDualApply T M) i j,mean_dual_pairing]
  change (M * linearOfChoi (choiOnPairs T.toLinearMap) (Matrix.single j i 1)).trace = _
  rw [linearOfChoi_of_choi]
  rfl

/-- A finite family of matrix inequalities and linear equalities.
    No channel, factorization, or rank constraint is part of feasibility. -/
def WinSDP (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ)
    (C : Sq (u.W × v.W)) : Prop :=
  C.PosSemidef ∧
  (∀ a b : u.W, (∑ j : v.W, C (a,j) (b,j)) = if a=b then 1 else 0) ∧
  linearOfChoi C u.core = v.core ∧
  ∀ q ∈ T, let s := (q:ℝ); (s⁻¹ • (u.columnᴴ * mpow (X 0) (-s) * u.column -
      (c^(-s)) • winDual C (v.columnᴴ * mpow (Y 0) (-s) * v.column))).PosSemidef

theorem winSDP_iff {u : WinFace X} {v : WinFace Y} {T : Finset ℚ}
    {C : Sq (u.W × v.W)} :
    WinSDP u v c T C ↔
    ∃ Ψ : CPTPMap u.W v.W, choiOnPairs Ψ.toLinearMap = C ∧
      Ψ.apply u.core = v.core ∧ ∀ q ∈ T, WinReads u v Ψ c (q:ℝ) := by
  constructor
  · rintro ⟨hp,ht,ha,hq⟩
    obtain ⟨Ψ,_,he⟩ := kraus_of_choi_psd (linearOfChoi C) ((choi_trace_iff C).mpr ht)
      (by rwa [choi_of_linearOfChoi])
    have hh : Ψ.toLinearMap = linearOfChoi C := LinearMap.ext he
    have hc : choiOnPairs Ψ.toLinearMap = C := by rw [hh,choi_of_linearOfChoi]
    refine ⟨Ψ,hc,(he _).trans ha,fun q h => ?_⟩
    rw [WinReads,← winDual_eq,hc]
    exact hq q h
  · rintro ⟨Ψ,rfl,ha,hq⟩
    refine ⟨channel_choi_psd _ (kraus_channel Ψ),(choi_trace_iff _).mp ?_,?_,fun q h => ?_⟩
    · rw [linearOfChoi_of_choi]
      exact Ψ.apply_trace
    · rw [linearOfChoi_of_choi]
      exact ha
    · dsimp only
      rw [winDual_eq]
      exact hq q h

end QuantumCommon
