import QuantumSpectral.Power

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable (X : I → Mat (Fin m)) (Y : J → Mat (Fin m))

/-- The two optimized direct exponents coincide with the worst pair.
Commutation is internal to each side. The two sides may be incompatible. -/
theorem commuting_iid [Nonempty I] [Nonempty J]
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (o : Bool) (r : ℝ) :
    direct (iid X) (iid Y) o r =
      ⨅ i, ⨅ j, pairRate (matTensorPow (X i)) (matTensorPow (Y j)) false r :=
  pairs_coincide (iid X) (iid Y) (fun n i => iid_positive (hx i) n)
    (fun n j => iid_positive (hy j) n) (iid_commute X cx) (iid_commute Y cy) r
    (fun i j => equal_pair (hx i) (hy j) r) o

end QuantumSpectral
