import QuantumCommon.ArcPick
import QuantumCommon.ArcTaylorOrbitProj
import QuantumCommon.ArcTaylorOrbitCard
import QuantumCommon.ArcSlackNorm

/-! An input projection commuting with every row, simultaneously capturing
the desired trace power up to a quadratic factor in the algebra dimension. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Sq I} {N : Sq J} {p D : ℝ} {S : StarSubalgebra ℂ (Sq I)}
    {R : StarSubalgebra ℂ (Sq J)} {X : τ → Sq I} {Y : τ → Sq J}

theorem arcPick_input [Nonempty I] (hm : M.PosSemidef) (hm' : M ∈ S)
    (hp : 1 ≤ p) (hd : 1 ≤ D) (hs : (finrank ℂ S:ℝ) ≤ D) :
    ∃ P : Sq I, P.IsHermitian ∧ P * P = P ∧ P.PosSemidef ∧
      (∀ A ∈ S, Commute P A) ∧ 0 < P.trace.re ∧
      arcSlackNorm M p * P.trace.re^(1-1/p) / D^2 ≤ (P*M).trace.re := by
  classical
  have hc := (Nat.cast_le (α := ℝ)).mpr (arcOrbit_card hm.1 hm')
  obtain ⟨t,⟨i,hi⟩,hq,h⟩ := arcPick_level hm.1.eigenvalues hm.eigenvalues_nonneg hp hd (hc.trans hs)
  let W := arcOrbitHigh S hm {t}
  have ht : 0 ≤ t := hi ▸ hm.eigenvalues_nonneg i
  have hfix (j : I) (e : hm.1.eigenvalues j = t) :
      (hm.1.eigenvectorUnitary : Sq I).col j ∈ W :=
    arcOrbitHigh_col S hm (show hm.1.eigenvalues j ∈ ({t}:Set ℝ) from e)
  have hz : (hm.1.eigenvectorUnitary : Sq I).col i ≠ 0 := by
    let U : Sq I := hm.1.eigenvectorUnitary
    have he : Uᴴ * U = 1 := Unitary.coe_star_mul_self hm.1.eigenvectorUnitary
    intro hz
    have hy : (Uᴴ *ᵥ U.col i) i = 1 := by
      change (Uᴴ * U) i i = 1
      rw [he,Matrix.one_apply_eq]
    change U.col i = 0 at hz
    rw [hz,mulVec_zero] at hy
    exact zero_ne_one hy
  have ha : 0 < finrank ℂ W :=
    (Module.finrank_pos_iff_of_free ℂ W).mpr
      ⟨⟨⟨_,hfix i hi⟩,0,fun e => hz (congrArg Subtype.val e)⟩⟩
  have he : (arcOrbitProj W).trace.re = (finrank ℂ W:ℝ) := by
    rw [arcOrbitProj_trace]; simp
  refine ⟨_,arcOrbitProj_hermitian W,arcOrbitProj_idem W,arcOrbitProj_pos W,?_,?_,?_⟩
  · exact fun _ hm => arcOrbitProj_commute (S:=S) (W:=W)
      (fun _ hg _ hv => arcOrbitHull_mem hg hv) hm
  · rw [he]; exact_mod_cast ha
  · rw [he,arcSlackNorm,arcPick_trace hm]
    refine (arcPick_loss hp hd ht (by exact_mod_cast hq) (Nat.cast_nonneg _)
      ?_ h).trans (arcPick_capture hm (arcOrbitProj_pos W) t fun j hj => arcOrbitProj_fix (hfix j hj))
    have e := (Nat.cast_le (α:=ℝ)).mpr (arcPick_dimension S hm t)
    rw [Nat.cast_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right hs (by positivity))

end QuantumCommon
