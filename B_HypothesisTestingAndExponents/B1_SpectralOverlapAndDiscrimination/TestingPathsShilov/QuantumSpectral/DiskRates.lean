import QuantumSpectral.DiskObstruction
import QuantumSpectral.PathFormula
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set Filter
variable {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}

def gapAt (S R : Set (Space m)) (d r t : ℝ) : Prop :=
  DiskCut (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t

/-- No extension principle is needed when a separating polynomial is given. -/
theorem disk_rate (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
    {t d r : ℝ} (ht : 0 < t) (ht' : t < 1)
    (cut : gapAt (range X) (range Y) d r t) (o : Bool) :
    (d:EReal) < compactRate X Y o r := by
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  have a := root_compact d kx hs
  have b := root_compact r ky hr
  obtain ⟨q,lo,hi⟩ := exists_between ht'
  obtain ⟨C,hc,p⟩ := radial_decompose a b
    (disk_cut_split (left_compact a) (right_compact b) cut) ht lo
  apply (compact_geometric kx ky hx hy o d r).mpr
  refine ⟨q,ht.trans lo,hi,C,hc,?_⟩
  cases o
  · exact Eventually.of_forall p
  · exact (Eventually.of_forall p).frequently

theorem gap_above {S R : Set (Space m)} (ext : SliceExtension m)
    (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    {d r t : ℝ} (ht : pathRadius S R d r < t) : gapAt S R d r t := by
  obtain ⟨_,_,_,_,lo,all,_⟩ := path_lower ks kr ns nr hs hr d r
  obtain ⟨a,ha,ha'⟩ := exists_between ht
  have pos := lo.trans_lt ht
  have h1 := root_compact d ks hs
  have h2 := root_compact r kr hr
  have miss : ¬ pathAt S R d r (a/t*t) := by
    rw [div_mul_cancel₀ _ pos.ne']
    exact fun p => ha.not_ge (all a p)
  obtain ⟨U,cl,l,b⟩ := separate_slice h1 h2 (root_units d hs) (root_units r hr)
    (div_pos (lo.trans_lt ha) pos) ((div_lt_one pos).mpr ha') miss
  have hk := poly_hull_compact ((left_compact h1).union (right_compact h2))
  exact ⟨U,(disk_iff_extension hk (hull_idem _) U).mpr
    (ext _ hk (hull_idem _) t pos U cl),l,b⟩

theorem disk_cut_iff (ext : SliceExtension m)
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
    (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ gapAt (range X) (range Y) d r t := by
  refine ⟨fun h => ?_,fun ⟨_,ht,lt,cut⟩ => disk_rate kx ky hx hy ht lt cut o⟩
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨t,lo,hi⟩ := exists_between (compact_gap kx ky hx hy o d r h)
  obtain ⟨_,_,_,_,z,_⟩ := path_lower kx ky (range_nonempty X) (range_nonempty Y) hs hr d r
  exact ⟨t,z.trans_lt lo,hi,gap_above ext kx ky (range_nonempty X) (range_nonempty Y) hs hr lo⟩

end QuantumSpectral
