import QuantumSpectral.FaithfulTesting
import QuantumSpectral.DirectDisk
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

open Interpolation

theorem radius_agreement (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    pathRadius S R d r = diskRadius S R d r := by
  obtain ⟨_,_,_,_,p,_⟩ := path_lower ks kr ns nr hs hr d r
  obtain ⟨_,_,_,_,q,_⟩ := disk_lower ks kr ns nr hs hr d r
  have e := tendsto_nhds_unique (path_limit (slice_all m) ks kr ns nr hs hr d r)
    (disk_limit ks kr ns nr hs hr d r)
  nlinarith

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)

include kx ky hx hy

theorem full_testing (d r : ℝ) :
    let L := range X
    let R := range Y
    pathRadius L R d r = diskRadius L R d r ∧
    Tendsto (fun n : ℕ => (blockLoss L R d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((pathRadius L R d r)^2)) ∧
    (∀ o, compactRate X Y o r = pathRate L R r) ∧
    pathRate L R r = diskRate L R r ∧
    compactRate X Y false r = compactRate X Y true r ∧
    (∀ o, (d:EReal) < compactRate X Y o r ↔ pathRadius L R d r < 1) ∧
    (∀ o, (d:EReal) < compactRate X Y o r ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ gapAt L R d r t) := by
  obtain ⟨a,b,c,_⟩ := compact_testing_full kx ky hx hy d r
  have eq := (c false).symm.trans (disk_rate_formula kx ky hx hy false r)
  refine ⟨radius_agreement kx ky (range_nonempty X) (range_nonempty Y) ?_ ?_ d r,a,c,eq,
    compact_agree_no_shilov kx ky hx hy r,b,fun o => one_separator kx ky hx hy o d r⟩
  · rintro _ ⟨i,rfl⟩
    exact hx i
  rintro _ ⟨j,rfl⟩
  exact hy j

omit kx ky in
theorem finite_testing_rate [Fintype I] [Fintype J] (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = pathRate (range X) (range Y) r :=
  finite_path_rate hx hy (slice_all m) o r

end QuantumSpectral

#print axioms QuantumSpectral.radius_agreement
#print axioms QuantumSpectral.full_testing
#print axioms QuantumSpectral.finite_testing_rate
