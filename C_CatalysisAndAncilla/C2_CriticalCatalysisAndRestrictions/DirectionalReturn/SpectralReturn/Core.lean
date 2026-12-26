import CommonReturn

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn

structure Spec (I : Type) [Fintype I] [DecidableEq I] where
  U : Matrix I I ℂ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  val : I → ℝ
  nn : ∀ i, 0 ≤ val i

variable {I : Type} [Fintype I] [DecidableEq I]

def Spec.op (a : Spec I) := a.U * diagonal (fun i => (a.val i : ℂ)) * a.Uᴴ
def wt (a b : Spec I) (i j : I) : ℝ :=
  √(a.val i) * √(b.val j) * ‖(a.Uᴴ * b.U) i j‖^2
def posn (a b : Spec I) (i j : I) : ℝ := log (a.val i) - log (b.val j)
def mass (a b : Spec I) := ∑ i, ∑ j, wt a b i j
def psi (x : ℝ) : ℝ := 1 / (exp (x/2) + exp (-(x/2)))
def harm (a b : Spec I) (t : ℝ) :=
  ∑ i, ∑ j, a.val i * (t*b.val j) / (a.val i+t*b.val j) * ‖(a.Uᴴ * b.U) i j‖^2
def smooth (E : Step) (q : ℝ) (n : ℕ) (x : ℝ) := ∑ w : Fin n → E.I,
  (∏ i, E.p (w i)) * psi (q * (E.value w : ℝ) + x)
def gap (C D : Step) (q J : ℝ) (d n : ℕ) (x : ℝ) :=
  √(n:ℝ) * (exp (-((d:ℝ)*J)) * smooth C q n x - smooth D q (n-d) x)

end SpectralReturn
