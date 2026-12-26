import PureTrace

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def PureTest (v : L → ℝ) (g : Packet L → ℝ)
    (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D →
    ∃ (x : X.D → ℂ) (z : ℝ), star x ⬝ᵥ x = 1 ∧
      z ∈ closure (Set.range (fun i => pureValue (M i X) (M i Y) x)) ∧
      (symRadius v g X / symRadius v g Y) * z ≤ 1

theorem pure_of_joint (m : ∀ i, Compatible (M i)) (b : JointLimit v g M) :
    PureTest v g M := by
  intro X Y hx hy
  obtain ⟨x,z,w,unit,t,h⟩ := b X Y hx hy
  let f := fun p : ℝ × ℝ => p.1 * p.2 / (Fintype.card Y.D : ℝ)
  have c : Continuous f := (continuous_fst.mul continuous_snd).div_const _
  refine ⟨x,f (z,w),unit,?_,?_⟩
  · apply _root_.mem_closure_iff.mpr
    intro U u mem
    obtain ⟨_, inside, i, rfl⟩ := _root_.mem_closure_iff.mp t (f ⁻¹' U) (u.preimage c) mem
    exact ⟨_, inside, i, pure_value ((m i).pos X) (M i Y) x⟩
  · simpa only [f, ← mul_div_assoc, ← mul_assoc] using h

theorem dimension_of_pure (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (b : PureTest v g M) : DimensionPeak v g M := by
  intro X Y hx hy
  obtain ⟨x,z,unit,t,h⟩ := b X Y hx hy
  have p := (ordinary_top r).pos Y hy
  have d : 0 < (Fintype.card Y.D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let U : Set ℝ := {w | symRadius v g X * w < 2 * symRadius v g Y}
  have op : IsOpen U := isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have mem : z ∈ U := by
    change symRadius v g X * z < 2 * symRadius v g Y
    rw [div_mul_eq_mul_div, div_le_iff₀ p] at h
    linarith only [h,p]
  obtain ⟨_, inside, i, rfl⟩ := _root_.mem_closure_iff.mp t U op mem
  refine ⟨i,bound_chain (sym_nonneg r X) p.le ((compatible_top (m i)).pos X hx)
    ((compatible_top (m i)).pos Y hy).le d.le (inverse_peak (M := M i) X ((m i).pos X) x unit)
    (trace_peak (m i) Y) ?_⟩
  change symRadius v g X * pureValue (M i X) (M i Y) x < 2 * symRadius v g Y at inside
  rw [pure_value ((m i).pos X), ← mul_div_assoc, ← mul_assoc, div_lt_iff₀ d,
    mul_right_comm 2] at inside
  exact inside.le

theorem pure_simultaneous (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (b : PureTest v g M) : FiniteTest v g M :=
  (peak_iff_finite r m).mp ((peak_iff_dimension r m).mpr (dimension_of_pure r m b))

theorem level_iff_finite (r : Ordinary v g) (m : ∀ i, Compatible (M i)) :
    LevelTest v g M ↔ FiniteTest v g M :=
  (peak_iff_level r m).symm.trans (peak_iff_finite r m)

#check pure_unit
#check ordered_prefix
#check symmetric_roots
#check many_strict_powers
#check rate_of_level_grid

end ExteriorPowers
#print axioms ExteriorPowers.PureTest
#print axioms ExteriorPowers.pure_of_joint
#print axioms ExteriorPowers.dimension_of_pure
#print axioms ExteriorPowers.pure_simultaneous
#print axioms ExteriorPowers.level_iff_finite
