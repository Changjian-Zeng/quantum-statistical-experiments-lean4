import AngleScores

noncomputable section
namespace FlagOrder
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles
open scoped ComplexOrder MatrixOrder Kronecker
open Classical
set_option maxHeartbeats 1500000

variable {J : Type} [Fintype J] [Nonempty J] (z : J → Point) (a : J → ℝ)

def share (x : Point) (k : J) := if x = z k then a k else 0
def mass (x : Point) := ∑ k, share z a x k

def distribute (x : Point) (k : J) :=
  if 0 < mass z a x then (mass z a x)⁻¹ * share z a x k
  else (Fintype.card J : ℝ)⁻¹

variable (ha : ∀ j, 0 < a j)
include ha
omit [Nonempty J] [Fintype J] in
theorem share_nonneg (x : Point) (k : J) : 0 ≤ share z a x k := by
  unfold share
  split
  · exact (ha k).le
  exact le_rfl

omit [Nonempty J] in
theorem mass_pos (j : J) : 0 < mass z a (z j) := by
  exact Finset.sum_pos' (fun k _ => share_nonneg z a ha _ k)
    ⟨j,Finset.mem_univ _,by simp [share,ha]⟩

theorem dist_nonneg (x : Point) (k : J) : 0 ≤ distribute z a x k := by
  unfold distribute
  split
  · exact mul_nonneg (inv_nonneg.mpr (show 0 < mass z a x by assumption).le)
      (share_nonneg z a ha x k)
  positivity

omit ha in
theorem dist_sum (x : Point) : ∑ k, distribute z a x k = 1 := by
  unfold distribute
  split_ifs with h
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'
  simp [nsmul_eq_mul,(Nat.cast_pos.mpr (Fintype.card_pos (α:=J)) : 0 < (Fintype.card J:ℝ)).ne']

omit [Nonempty J] in
theorem redistribute {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : Point → E) (k : J) :
    ∑ j, distribute z a (z j) k • (a j • f (z j)) = a k • f (z k) := by
  have eq (j : J) : distribute z a (z j) k • (a j • f (z j)) =
      share z a (z k) j • ((mass z a (z k))⁻¹ • (a k • f (z k))) := by
    rw [distribute,ite_eq_left (mass_pos z a ha j)]
    by_cases e : z j = z k
    · rw [e]
      simp only [share,ite_true,smul_smul,e]
      congr 1
      ring
    simp [share,e,Ne.symm e]
  simp_rw [eq]
  rw [← Finset.sum_smul]
  exact smul_inv_smul₀ (mass_pos z a ha k).ne' _

end FlagOrder