import Redistribute

noncomputable section
namespace FlagOrder
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles Real
open scoped ComplexOrder MatrixOrder Kronecker
open Classical
set_option maxHeartbeats 1800000

variable {J : Type} [Fintype J] {M : Type} [Zero M] {R : J → Type} [∀ j, Fintype (R j)]

def pad (T : (j : J) → R j → M) (j : J) (p : Σ i, R i) := if j = p.1 then T p.1 p.2 else 0

theorem pad_sum {E : Type} [AddCommMonoid E] (T : (j : J) → R j → M) (j : J) (f : M → E)
    (h : f 0 = 0) : ∑ p, f (pad T j p) = ∑ r, f (T j r) := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro k _ hk
    simp [pad,h,Ne.symm hk])]
  simp [pad]

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [Nonempty J]
    (p : J → Trial I O) (a : J → ℝ)

def dest (k j : J) (r : (p j).R) := √(distribute (fun i => (p i).start) a ((p j).dest r) k) • (p j).K r

def operators (j k : J) := pad (dest p a k) j

variable (ha : ∀ j, 0 < a j)
include ha
theorem operators_tp (j : J) :
    ∑ k, ∑ r, (operators p a j k r)ᴴ * operators p a j k r = 1 := by
  have eq (k : J) : ∑ r, (operators p a j k r)ᴴ * operators p a j k r =
      ∑ r, distribute (fun i => (p i).start) a ((p j).dest r) k • (((p j).K r)ᴴ * (p j).K r) := by
    rw [show ∑ r, (operators p a j k r)ᴴ * operators p a j k r = _ from
      pad_sum (dest p a k) j (fun A => Aᴴ * A) (by simp)]
    simp only [dest,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_self_sqrt (dist_nonneg _ _ ha _ _)]
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,dist_sum,one_smul]
  exact (p j).tp

theorem action (j k : J) (W : Matrix (I × Bool) (I × Bool) ℂ) :
    applyFamily (operators p a j k) W =
      ∑ r, distribute (fun i => (p i).start) a ((p j).dest r) k •
        ((p j).K r * W * ((p j).K r)ᴴ) := by
  unfold applyFamily
  rw [show ∑ r, operators p a j k r * W * (operators p a j k r)ᴴ = _ from
    pad_sum (dest p a k) j (fun A => A * W * Aᴴ) (by simp)]
  simp only [dest,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_self_sqrt (dist_nonneg _ _ ha _ _)]

theorem allocation {X : Matrix I I ℂ} {U : Matrix O O ℂ} {u : Point → Bool → ℂ}
    {w : Point → ℝ} (h : Balance w u X U p a) (k : J) :
    ∑ j, (a j*w (p j).start) • applyFamily (operators p a j k) (input X u (p j).start) =
      (a k*w (p k).start) • output U u (p k).start := by
  simp_rw [action p a ha]
  rw [h (fun x => distribute (fun i => (p i).start) a x k)]
  simpa only [mul_smul] using redistribute (fun i => (p i).start) a ha
    (fun x => w x • output U u x) k

end FlagOrder
