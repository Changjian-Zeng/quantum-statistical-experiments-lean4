import QuantumCommon.IndexDegreeDiag
import QuantumCommon.Operational

/-! Equality of profile powers yields an ordinary channel at the stated block lengths. -/
noncomputable section
namespace QuantumCommon
open BlockDiagMemory
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {x z : ι → ℝ} {p q : κ → ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem indexDegree_law_pos (hx : ∀ i, 0 < x i) (n : ℕ) (u : Fin n → ι) :
    0 < law x n u := Finset.prod_pos fun i _ => hx (u i)

/-- The profile of product laws is a power on the whole closed interval. -/
theorem indexDegree_profile_law (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (diagLaw (law x n)) (diagLaw (law z n)) t =
      commonProfile (diagLaw x) (diagLaw z) t ^ n := by
  rw [indexDegree_diag_profile (indexDegree_law_pos hx n) (indexDegree_law_pos hz n) ht,
    indexDegree_diag_profile hx hz ht]
  have he := Fintype.prod_sum
    (fun (_ : Fin n) (i : ι) => x i * Real.exp (Real.log (z i / x i) * t))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  rw [he]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold law
  rw [← Finset.prod_div_distrib,
    Real.log_prod (fun k _ => (div_pos (hz (u k)) (hx (u k))).ne'),
    Finset.sum_mul, Real.exp_sum, Finset.prod_mul_distrib]

private theorem indexDegree_diag_power (x z : ι → ℝ) (n : ℕ) :
    (fun i => tensorPowerMat (binaryRows (diagLaw x) (diagLaw z) i) n) =
      binaryRows (diagLaw (law x n)) (diagLaw (law z n)) := by
  funext i
  fin_cases i
  · exact law_diag x n
  · exact law_diag z n

/-- Neither attainment of a rate nor an auxiliary experiment is required. -/
theorem indexDegree_diag_blocks (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) {n m : ℕ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
      commonProfile (diagLaw x) (diagLaw z) t ^ n = commonProfile (diagLaw p) (diagLaw q) t ^ m) :
    plainBlocks (binaryRows (diagLaw x) (diagLaw z)) (binaryRows (diagLaw p) (diagLaw q)) n m := by
  rw [plainBlocks, indexDegree_diag_power, indexDegree_diag_power]
  refine indexDegree_diag_exact (indexDegree_law_pos hx n) (indexDegree_law_pos hz n)
    (indexDegree_law_pos hp m) (indexDegree_law_pos hq m) ?_
  intro t ht
  rw [indexDegree_profile_law hx hz n ht, indexDegree_profile_law hp hq m ht, h t ht]

end QuantumCommon
