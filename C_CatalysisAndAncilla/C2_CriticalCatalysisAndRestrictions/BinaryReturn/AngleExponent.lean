import AngleExtension
import ExponentLimit

noncomputable section
namespace AngleExponent
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s P β c b : ℝ}

theorem comparison (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (a : AdmissibleComparison X Y U V) : Comparison X Y U V := by
  intro r s P G H g h p q l
  have z := (Complex.nonneg_iff.mp (trace_product g hu)).1
  have w := (Complex.nonneg_iff.mp (trace_product h hv)).1
  by_cases t : P ≤ 0
  · exact t.trans (add_nonneg z w)
  have m := not_le.mp t
  cases r with
  | none => exact a none s P G H g h p q trivial l
  | some β =>
    have k := (limited_iff hx hy (hu.add hv) hv g h q).mp l
    have i : V ≤ U+V := le_add_of_nonneg_left hu.nonneg
    rcases p.eq_or_lt with b|b
    · subst s
      rcases le_or_gt β 0 with v|v
      · exact (nonpositive_bound hx hy tx ty hu hv tu tv (le_add_of_nonneg_right hv.nonneg)
          i le_rfl g h v k).trans (le_add_of_nonneg_right w)
      have e := positive_bound hx hy tx ty hv tv i le_rfl g h m v k
      exact a (some β) 0 P G H g h le_rfl q (by simpa [Admissible] using e) l
    have e := interior_bound hx hy tx ty hv tv i le_rfl g h m b q k
    have d := interior_bound hy hx ty tx hv tv le_rfl i h g m (sub_pos.mpr q)
      (sub_lt_self _ b) (FlagPowers.flip b q k)
    rw [sub_sub_cancel] at d
    refine a (some β) s P G H g h p q ?_ l
    change 2 * max s (1-s) ≤ β
    rcases le_total s (1-s) with k|k
    · rwa [max_eq_right k]
    rwa [max_eq_left k]

theorem comparison_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    AdmissibleComparison X Y U V ↔ Comparison X Y U V :=
  ⟨comparison hx hy tx ty hu hv tu tv,fun h β s P G H g k p q _ => h β s P G H g k p q⟩

theorem of_admissible (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (a : AdmissibleComparison X Y U V) (d : ℝ) (hd : 0 < d) (hd' : d < 1)
    (C : ℝ) (hc : 1 < C) (s : ℝ) (p : 0 ≤ s) (q : s ≤ 1) :
    Nonempty (AngleExtension.Estimate X Y (blend d U V) V s C) :=
  AngleExtension.of_comparison hx hy e tx ty hu hv tv
    (comparison hx hy tx ty hu hv tu tv a) d hd hd' C hc s p q

theorem of_tests (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (a : AdmissibleTests X Y U V) (d : ℝ) (hd : 0 < d) (hd' : d < 1)
    (C : ℝ) (hc : 1 < C) (s : ℝ) (p : 0 ≤ s) (q : s ≤ 1) :
    Nonempty (AngleExtension.Estimate X Y (blend d U V) V s C) :=
  of_admissible hx hy e tx ty hu hv tu tv
    ((admissible_iff hx hy e tx ty hu hv tu tv).mp a) d hd hd' C hc s p q

end AngleExponent
