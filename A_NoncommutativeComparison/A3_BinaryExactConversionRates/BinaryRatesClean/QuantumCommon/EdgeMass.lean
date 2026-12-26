import QuantumCommon.EdgeRegionPair
import QuantumCommon.SingularPairPower

/-! If the limiting common root is itself a one-copy common trace,
the entire sequence of maximal common masses is geometric. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

theorem mass_of_root_witness {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hw : commonRoot A B ∈ commonTraces A B) (n : ℕ) :
    maximalMass A B n = commonRoot A B ^ n := by
  refine le_antisymm ?_ (le_csSup ⟨_,subtrace_le⟩ (common_trace_tpow hw n))
  apply csSup_le ⟨_, common_trace_tpow hw n⟩
  intro c hc
  exact (trace_le_root (tpow_psd ha n) (tpow_psd hb n) hc).trans_eq (root_tpow ha hb n)

variable {x y : ℝ}

theorem cross_witness (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    commonRoot (crossLeft x) (crossRight y) ∈ commonTraces (crossLeft x) (crossRight y) := by
  rw [cross_root hx hy]
  let c := min x y
  have hc : 0 ≤ c := le_min hx.1 hy.1
  have hx' : c ≤ x := min_le_left x y
  have hy' : c ≤ y := min_le_right x y
  let Z : Sq (Fin 3) := diagonal ![(c:ℂ),0,0]
  refine ⟨Z,?_,?_,?_,?_⟩
  · unfold Z
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hc]
  · unfold Z crossLeft
    rw [diagonal_sub,posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hx',sub_nonneg]
    exact_mod_cast hx.2
  · unfold Z crossRight
    rw [diagonal_sub,posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hy',sub_nonneg]
    exact_mod_cast hy.2
  · simp [Z,trace_diagonal,Fin.sum_univ_succ,c]

theorem cross_mass (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    maximalMass (crossLeft x) (crossRight y) n = min (x^n) (y^n) := by
  rw [mass_of_root_witness (crossLeft_state hx).1 (crossRight_state hy).1
    (cross_witness hx hy),cross_root hx hy]
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hx.1 h n)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hy.1 h n)]

end QuantumCommon
