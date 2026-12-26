import DirectBarrier
import DirectPathUpper

noncomputable section
namespace QuantumSpectral
open Filter Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {X Y : Fin 2 → Space m}

/-- The original test uses one effect for all labels at every length.
The strict second error condition is the same for both first error conventions. -/
theorem semidefinite_path_cut (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (o : Bool) (d r : ℝ) :
    (d : EReal) < direct (repeated X) (repeated Y) o r ↔
      pathRadius (range X) (range Y) d r < 1 := by
  refine ⟨finite_path_gap hx hy o d r,fun h => ?_⟩
  obtain ⟨ε,he,ok⟩ := finite_path_upper (finite_range X) (finite_range Y) d r
    (fun _ => finite_local_shift ((finite_range X).image _) ((finite_range Y).image _)) h
  refine (direct_polynomial_cut hx hy o d r).mpr ⟨ε,he,?_⟩
  cases o
  · exact ok
  · exact ok.frequently

theorem semidefinite_direct_eq (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (r : ℝ) :
    direct (repeated X) (repeated Y) false r = direct (repeated X) (repeated Y) true r :=
  cuts_equal fun d => (semidefinite_path_cut hx hy false d r).trans
    (semidefinite_path_cut hx hy true d r).symm

/-- A strict gap can be detected at a rational height parameter even when
one of the exponents is infinite. -/
theorem semidefinite_strict_cut (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (o : Bool) (r : ℝ) (H : EReal) :
    direct (repeated X) (repeated Y) o r < H ↔
      ∃ d : ℚ, 1 ≤ pathRadius (range X) (range Y) d r ∧ ((d:ℝ):EReal) < H := by
  constructor
  · intro h
    obtain ⟨l,hl,lh⟩ := EReal.exists_between_coe_real h
    obtain ⟨u,lu,uh⟩ := EReal.exists_between_coe_real lh
    obtain ⟨d,ld,du⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp lu)
    refine ⟨d,le_of_not_gt fun bad => ?_,(EReal.coe_lt_coe_iff.mpr du).trans uh⟩
    exact (hl.trans (EReal.coe_lt_coe_iff.mpr ld)).asymm
      ((semidefinite_path_cut hx hy o d r).mpr bad)
  rintro ⟨d,hd,dh⟩
  exact lt_of_le_of_lt (le_of_not_gt fun h =>
    hd.not_gt ((semidefinite_path_cut hx hy o d r).mp h)) dh

end QuantumSpectral

#print axioms QuantumSpectral.semidefinite_path_cut
#print axioms QuantumSpectral.semidefinite_direct_eq
#print axioms QuantumSpectral.semidefinite_strict_cut
