import QuantumSpectral.PathLoss
import QuantumSpectral.FactorFamily
import QuantumSpectral.OptimalLevel
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}

theorem word_scale (X : Space m) (d : ℝ) (n : ℕ) :
    matTensorPow ((Real.exp d : ℂ) • X) n =
      (scale d n : ℂ) • matTensorPow X n := by
  induction n with
  | zero =>
    change (1 : Space 1) = (scale d 0 : ℂ) • (1 : Space 1)
    simp [scale]
  | succ n ih =>
    change matTensor (matTensorPow ((Real.exp d : ℂ) • X) n) ((Real.exp d : ℂ) • X) =
      (scale d (n+1) : ℂ) • matTensor (matTensorPow X n) X
    have e : scale d (n+1) = scale d n * Real.exp d := by
      simp only [scale,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add]
    rw [ih,e,Complex.ofReal_mul]
    ext i j
    simp only [matTensor_apply,Matrix.smul_apply,smul_eq_mul]
    ring

def blockRows (S : Set (Space m)) (d : ℝ) (n : ℕ) :=
  (fun X => (scale d n : ℂ) • matTensorPow X n) '' S

theorem left_root (S : Set (Space m)) (hs : ∀ X ∈ S, X.PosDef) (d : ℝ) (n : ℕ) :
    leftWords (rootAt d '' S) n = blockRows S d n := by
  rw [leftWords,blockRows,Set.image_image]
  apply Set.image_congr
  intro X hx
  rw [(root_both d (hs X hx)).1,word_scale]

theorem right_root (S : Set (Space m)) (hs : ∀ X ∈ S, X.PosDef) (d : ℝ) (n : ℕ) :
    rightWords (rootAt d '' S) n = blockRows S d n := by
  rw [rightWords,blockRows,Set.image_image]
  apply Set.image_congr
  intro X hx
  rw [(root_both d (hs X hx)).2.1,word_scale]

def pathAt (S R : Set (Space m)) (d r t : ℝ) :=
  SlicePath (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t

def blockLoss (S R : Set (Space m)) (d r : ℝ) (n : ℕ) :=
  loss (blockRows S d n) (blockRows R r n)

theorem block_optimal (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    (d r : ℝ) (n : ℕ) :
    Allows (blockRows S d n) (blockRows R r n) (blockLoss S R d r n) := by
  unfold blockLoss
  rw [← left_root S hs,← right_root R hr]
  exact words_loss (ns.image _) (root_compact d ks hs) (nr.image _) (root_compact r kr hr) _

theorem root_units (d : ℝ) (hs : ∀ X ∈ S, X.PosDef) :
    ∀ X ∈ rootAt d '' S, IsUnit X := by
  rintro _ ⟨X,hx,rfl⟩
  exact (root_both d (hs X hx)).2.2

end QuantumSpectral
