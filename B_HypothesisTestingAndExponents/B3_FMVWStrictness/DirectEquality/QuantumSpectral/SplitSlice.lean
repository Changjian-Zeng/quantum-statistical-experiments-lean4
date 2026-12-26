import QuantumSpectral.SliceAlgebra
import QuantumSpectral.SlicePartition
import QuantumSpectral.DomainCompact
import QuantumSpectral.FiniteLower
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set
variable {A B K : Set (Space m)} {t : ℝ}

theorem uniform_bound {f : Space m → ℂ} (hk : IsCompact K) (hf : Approximable K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ∈ K, ‖f Z‖ ≤ C := by
  obtain ⟨p,hp,l⟩ := hf 1 one_pos
  obtain ⟨b,hb⟩ := (hk.image hp.cont).isBounded.exists_norm_le
  refine ⟨|b|+1,by positivity,fun Z hz => ?_⟩
  have m1 := hb (p Z) ⟨Z,hz,rfl⟩
  have m2 := l Z hz
  rw [norm_sub_rev] at m2
  linarith [norm_sub_norm_le (f Z) (p Z),le_abs_self b]

theorem slice_split (hk : IsCompact (hull (A ∪ B)))
    {U : Set (TraceSlice (hull (A ∪ B)) t)} (e : ExtendsSlice (hull (A ∪ B)) t U)
    (ha : ∀ Z : TraceSlice (hull (A ∪ B)) t, Z.val ∈ A → Z ∈ U) (hb : ∀ Z : TraceSlice (hull (A ∪ B)) t, Z.val ∈ B → Z ∉ U) : BoundedSplit A B t := by
  obtain ⟨f,hf,l,r⟩ := e
  obtain ⟨C,hc,large⟩ := uniform_bound hk hf
  have al : A ⊆ hull (A ∪ B) := Set.Subset.trans subset_union_left (subset_hull _)
  have br : B ⊆ hull (A ∪ B) := Set.Subset.trans subset_union_right (subset_hull _)
  refine ⟨C+2,by positivity,?_⟩
  intro ε he
  obtain ⟨p,hp,k⟩ := hf (min ε 1) (lt_min he one_pos)
  have big (Z) (hz : Z ∈ hull (A ∪ B)) : ‖p Z‖ ≤ C+1 := by
    linarith [norm_sub_norm_le (p Z) (f Z),k Z hz,large Z hz,min_le_right ε 1]
  refine ⟨p,hp,fun Z hz => by linarith [big Z (al hz)],fun Z hz => ?_,?_,?_⟩
  · have m1 := norm_sub_le (1:ℂ) (p Z)
    rw [norm_one] at m1
    linarith [big Z (br hz)]
  · intro Z hz h
    have a : f Z = 0 := l ⟨Z,al hz,h⟩ (ha _ hz)
    simpa only [a,sub_zero] using (k Z (al hz)).trans (min_le_left ε 1)
  · intro Z hz h
    have a : f Z = 1 := r ⟨Z,br hz,h⟩ (hb _ hz)
    rw [norm_sub_rev]
    simpa only [a] using (k Z (br hz)).trans (min_le_left ε 1)

theorem split_above (ext : SliceExtension m) {S R : Set (Space m)}
    (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    {d r : ℝ} (ht : pathRadius S R d r < t) :
    BoundedSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t := by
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
  exact slice_split hk (ext _ hk (hull_idem _) t pos U cl) l b

end QuantumSpectral
