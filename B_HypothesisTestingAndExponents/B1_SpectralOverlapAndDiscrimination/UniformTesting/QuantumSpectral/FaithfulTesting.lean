import QuantumSpectral.GlueClosure
import QuantumSpectral.TestingTheorem
import QuantumSpectral.DiskRates

/-! Compact faithful composite testing. The interpolation premise is discharged
in the present package, without changing the definitions of the earlier theorem. -/
noncomputable section
namespace QuantumSpectral.Interpolation
open QuantumSpectral Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {m : ℕ}

theorem slice_all (m : ℕ) : SliceExtension m := shilov_slice shilov m

theorem compact_testing_full
    {I J : Type} [Nonempty I] [Nonempty J] {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef) (d r : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((pathRadius (range X) (range Y) d r)^2)) ∧
    (∀ o, (d:EReal) < compactRate X Y o r ↔ pathRadius (range X) (range Y) d r < 1) ∧
    (∀ o, compactRate X Y o r = pathRate (range X) (range Y) r) ∧
    compactRate X Y false r = compactRate X Y true r :=
  QuantumSpectral.compact_testing shilov kx ky hx hy d r

theorem disk_cut_full
    {I J : Type} [Nonempty I] [Nonempty J] {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
    (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ gapAt (range X) (range Y) d r t :=
  disk_cut_iff (slice_all m) kx ky hx hy o d r

end QuantumSpectral.Interpolation
#print axioms QuantumSpectral.Interpolation.shilov
#print axioms QuantumSpectral.Interpolation.slice_all
#print axioms QuantumSpectral.Interpolation.compact_testing_full
#print axioms QuantumSpectral.Interpolation.disk_cut_full
