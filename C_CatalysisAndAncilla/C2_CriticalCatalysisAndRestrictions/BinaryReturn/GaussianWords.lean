import GaussianWeights
import LatticeReturn.ReturnWords
import QuantumCommon.Laws
import QuantumFlags.LabelBlocks

noncomputable section
namespace GaussianCuts
open LatticeReturn Real QuantumFlags QuantumCommon BlockDiagMemory
set_option maxHeartbeats 1500000

def rows (E : Step) (i : Fin 2) := labelState (E.prob (if i=0 then 1/2 else -(1/2)))
def word (E : Step) (n : ℕ) (t : ℝ) := law (E.prob t) n

theorem powers (E : Step) (n : ℕ) (i : Fin 2) :
    tensorPowerMat (rows E i) n = labelState (word E n (if i=0 then 1/2 else -(1/2))) :=
  law_diag _ _

theorem pos (E : Step) (n : ℕ) (t : ℝ) (w : Fin n → E.I) :
    0 < word E n t w := by
  unfold word law
  exact Finset.prod_pos fun _ _ => E.prob_pos _ _

theorem tilted (a r x : ℝ) (ha : 0 < a) :
    let p := a * exp (r+1/2*x)
    let q := a * exp (r+ -(1/2)*x)
    √(p*q) = a * exp r ∧ log (p/q) = x := by
  dsimp only
  constructor
  · rw [← sq_eq_sq₀ (sqrt_nonneg _) (by positivity),sq_sqrt (by positivity),
      mul_pow,pow_two (exp r),← exp_add]
    rw [mul_mul_mul_comm,← exp_add,show r+1/2*x+(r+ -(1/2)*x)=r+r by ring]
    ring
  rw [mul_div_mul_left _ _ ha.ne',← exp_sub,log_exp]
  ring

theorem readout (E : Step) {J : ℝ} (h : E.G (1/2) = J) (n : ℕ) (g : ℝ → ℝ) :
    (∑ w : Fin n → E.I, √(word E n (1/2) w * word E n (-(1/2)) w) *
      g (0-log (word E n (1/2) w / word E n (-(1/2)) w))) =
    exp (-(n:ℝ)*J) * average E n (fun i => g (-(i:ℝ))) := by
  rw [average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp [word,law]
  rw [ReturnGrid.letters_exp E _ h,ReturnGrid.letters_exp E _ ((ReturnGrid.negative_partition E).trans h)]
  have pair := tilted (∏ i, E.p (w i)) (-(n:ℝ)*J) (E.value w)
    (Finset.prod_pos fun _ _ => E.pos _)
  dsimp only at pair
  rw [pair.1,pair.2,zero_sub]
  ring

end GaussianCuts
