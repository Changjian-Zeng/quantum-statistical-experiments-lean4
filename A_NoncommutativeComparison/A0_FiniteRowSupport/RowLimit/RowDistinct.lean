import RowMasked

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

def pairWeights (i j : T) : Weights T where
  w t := ((if t = i then 1 else 0) + (if t = j then 1 else 0)) / 2
  pos t := by split_ifs <;> norm_num
  norm := by rw [← Finset.sum_div,Finset.sum_add_distrib]; simp

def pairMask (i j : T) : Mask T :=
  ⟨pairWeights i j,Set.univ,fun _ _ => Set.mem_univ _⟩

theorem pair_mean (i j : T) (x : T → ℝ) :
    meanLog (pairWeights i j) x = (Real.log (x i) + Real.log (x j)) / 2 := by
  simp only [meanLog,pairWeights,div_mul_eq_mul_div,add_mul,← Finset.sum_div,
    Finset.sum_add_distrib]
  simp

theorem pair_le (X : Table T) (i j : T) : low (pairMask i j) X ≤ overlap X i j := by
  unfold low overlap
  refine Finset.sum_le_sum fun a _ => ?_
  unfold mass
  split
  next h =>
    have hi := h i (Set.mem_univ i)
    have hj := h j (Set.mem_univ j)
    change Real.exp (meanLog (pairWeights i j) (column X a)) ≤ _
    rw [pair_mean]
    simp only [column]
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Real.exp_add,add_halves,Real.exp_add,Real.exp_log hi,Real.exp_log hj]
  exact Real.sqrt_nonneg _

theorem distinguish {j : T} (hx : shared X) (h : X.row i ≠ X.row j) :
    0 < -Real.log (low (pairMask i j) X) :=
  neg_pos.mpr (Real.log_neg (low_pos _ hx) ((pair_le X i j).trans_lt (overlap_lt h)))

end RowSpectrum

#print axioms RowSpectrum.pairWeights
#print axioms RowSpectrum.pairMask
#print axioms RowSpectrum.pair_mean
#print axioms RowSpectrum.pair_le
#print axioms RowSpectrum.distinguish
