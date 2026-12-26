import QuantumSpectral.Formula
import QuantumSpectral.TraceMoment
import QuantumSpectral.Commuting

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped ComplexOrder MatrixOrder

variable {m : ℕ} {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The optimization is over the open interval. Zero overlap yields infinity. -/
def hoeffding (A B : Mat (Fin m)) (r : ℝ) : EReal :=
  ⨆ t : ℝ, ⨆ (_ : t ∈ Ioo (0:ℝ) 1),
    valueAt r t (matPosRpow A t * matPosRpow B (1-t)).trace.re

theorem pair_formula {A B : Mat (Fin m)} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (o : Bool) (r : ℝ) :
    pairRate (matTensorPow A) (matTensorPow B) o r = hoeffding A B r := by
  obtain ⟨E,F,h⟩ := trace_moment ha hb
  rw [variational ha hb E F o r, hoeffding]
  simp only [h]

/-- Each pair may use its own slope in the variational expression.
The test at each length must be shared across all rows. -/
theorem direct_formula (X : I → Mat (Fin m)) (Y : J → Mat (Fin m))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (o : Bool) (r : ℝ) :
    direct (iid X) (iid Y) o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r := by
  rw [commuting_iid X Y hx hy cx cy]
  exact iInf_congr fun i => iInf_congr fun j => pair_formula (hx i) (hy j) false r

theorem direct_upper (X : I → Mat (Fin m)) (Y : J → Mat (Fin m))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (o : Bool) (r : ℝ) :
    direct (iid X) (iid Y) o r ≤ ⨅ i, ⨅ j, hoeffding (X i) (Y j) r := by
  apply le_trans (direct_pair_upper (iid X) (iid Y) o r)
  exact le_of_eq (iInf_congr fun i => iInf_congr fun j => pair_formula (hx i) (hy j) o r)

end QuantumSpectral
