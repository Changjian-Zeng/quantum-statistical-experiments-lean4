import QuantumSpectral.StrictWindow
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Filter Set

variable {I J : Type} {d r : ℝ} {o : Bool}
    {X : I → Space m} {Y : J → Space m}

theorem path_gap (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
    (ok : possible (repeated X) (repeated Y) o d r) :
    pathRadius (range X) (range Y) d r < 1 := by
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨ε,he,h⟩ := scaled_rows X Y ok
  let a := Real.exp (-ε/4)
  have ha : 0 < a := Real.exp_pos _
  have lt : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply lt_of_le_of_lt _ lt
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  intro t ht
  rcases ht with h0|⟨hp,p⟩
  · exact h0.trans_le ha.le
  by_contra! bad
  obtain ⟨N,lower⟩ := path_necessary (root_compact d kx hs) (root_compact r ky hr)
    (root_units d hs) (root_units r hr) p hp.le ha lt
  obtain ⟨n,allow,small⟩ :=
    (h.frequent.and_eventually (fixed_rate_gap he bad N)).exists
  apply small.not_ge
  apply lower
  rw [left_root _ hs,right_root _ hr]
  exact allow

theorem direct_path_gap [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
    (hit : (d:EReal) < direct (repeated X) (repeated Y) o r) :
    pathRadius (range X) (range Y) d r < 1 :=
  path_gap (finite_range X).isCompact (finite_range Y).isCompact hx hy
    ((direct_lt _ _ o d r).mp hit)

theorem direct_path_barrier [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
    {t : ℝ} (ht : 1 ≤ t) (p : pathAt (range X) (range Y) d r t) (o : Bool) :
    direct (repeated X) (repeated Y) o r ≤ (d:EReal) := by
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨_,_,_,_,_,le,_⟩ := path_lower (finite_range X).isCompact (finite_range Y).isCompact
    (range_nonempty X) (range_nonempty Y) hs hr d r
  exact le_of_not_gt fun hit => (direct_path_gap hx hy hit).not_ge (ht.trans (le t p))

end QuantumSpectral
