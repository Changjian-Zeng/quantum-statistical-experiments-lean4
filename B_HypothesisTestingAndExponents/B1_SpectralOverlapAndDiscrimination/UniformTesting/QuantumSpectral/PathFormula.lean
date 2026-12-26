import QuantumSpectral.GeometricCut
import QuantumSpectral.CompactRate
import QuantumSpectral.LimitFormula

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set Filter
variable {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)

def pathRate (S R : Set (Space m)) (r : ℝ) : EReal :=
  ⨆ d : ℝ, ⨆ (_ : pathRadius S R d r < 1), (d:EReal)

include kx ky hx hy

theorem compact_geometric (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 < C ∧ Occ o (fun n =>
        Decomposes (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y))
          n (C*q^n)) :=
  (compact_lt kx ky o d r).trans (geometric_cut X Y hx hy o d r)

theorem compact_gap (o : Bool) (d r : ℝ) (h : (d:EReal) < compactRate X Y o r) :
    pathRadius (range X) (range Y) d r < 1 :=
  path_gap kx ky hx hy ((compact_lt kx ky o d r).mp h)

theorem compact_path_upper (o : Bool) (r : ℝ) :
    compactRate X Y o r ≤ pathRate (range X) (range Y) r := by
  by_contra! h
  obtain ⟨d,lo,hi⟩ := EReal.exists_between_coe_real h
  exact lo.not_ge (le_iSup_of_le d
    (le_iSup_of_le (compact_gap kx ky hx hy o d r hi) le_rfl))

theorem compact_path_iff (ext : SliceExtension m) (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔ pathRadius (range X) (range Y) d r < 1 := by
  refine ⟨compact_gap kx ky hx hy o d r,fun hit => ?_⟩
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨_,_,_,_,lo,_⟩ := path_lower kx ky (range_nonempty X) (range_nonempty Y) hs hr d r
  obtain ⟨q,hq,q1⟩ := exists_between hit
  obtain ⟨C,hc,h⟩ := path_decompose ext kx ky (range_nonempty X) (range_nonempty Y) hs hr hq
  apply (compact_geometric kx ky hx hy o d r).mpr
  refine ⟨q,lo.trans_lt hq,q1,C,hc,?_⟩
  cases o
  · exact Eventually.of_forall h
  · exact (Eventually.of_forall h).frequently

theorem compact_path_rate (ext : SliceExtension m) (o : Bool) (r : ℝ) :
    compactRate X Y o r = pathRate (range X) (range Y) r := by
  refine le_antisymm (compact_path_upper kx ky hx hy o r) ?_
  exact iSup_le fun d => iSup_le fun h => ((compact_path_iff kx ky hx hy ext o d r).mpr h).le

theorem compact_agree (ext : SliceExtension m) (r : ℝ) :
    compactRate X Y false r = compactRate X Y true r :=
  (compact_path_rate kx ky hx hy ext false r).trans
    (compact_path_rate kx ky hx hy ext true r).symm

omit kx ky in
theorem finite_path_rate [Fintype I] [Fintype J] (ext : SliceExtension m) (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = pathRate (range X) (range Y) r :=
  (compact_finite X Y o r).symm.trans (compact_path_rate (finite_range X).isCompact
    (finite_range Y).isCompact hx hy ext o r)

end QuantumSpectral
