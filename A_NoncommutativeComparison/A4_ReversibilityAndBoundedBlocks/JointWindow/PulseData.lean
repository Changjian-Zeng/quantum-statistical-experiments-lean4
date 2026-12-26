import PulseDirections

noncomputable section
namespace LieMemory
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {h d : ℕ}

structure PulseData (X : Fin h → Space d) (a : Fin h) where
  K : Set ℝ
  Z : ℝ → Space d
  compact : IsCompact K
  measurable : Measurable Z
  bounded : ∃ M : ℝ, ∀ u, ‖Z u‖ ≤ M
  outside : ∀ u ∉ K, Z u = 0
  legal : ∀ u, ∃ j : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1,
    Z u = s • siteVector X a j (fun _ => 1) u

namespace PulseData

def zero (X : Fin h → Space d) (a : Fin h) : PulseData X a where
  K := ∅
  Z := fun _ => 0
  compact := isCompact_empty
  measurable := measurable_const
  bounded := ⟨0,fun _ => (norm_zero.trans_le le_rfl)⟩
  outside _ _ := rfl
  legal _ := ⟨a,0,⟨le_rfl,zero_le_one⟩,(zero_smul ℝ _).symm⟩

theorem nonempty (X : Fin h → Space d) (a : Fin h) : Nonempty (PulseData X a) :=
  ⟨zero X a⟩

attribute [instance] nonempty

variable {X : Fin h → Space d} {a : Fin h} (P : PulseData X a)

theorem mem (u : ℝ) : P.Z u ∈ directions X a := by
  obtain ⟨j,s,_,e⟩ := P.legal u
  rw [e]
  refine (directions X a).smul_mem _ ?_
  have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
  simp only [siteVector, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact stable_turn hh (stable_action _ _) u _ (stable_includes _ _ ⟨j,rfl⟩)

theorem hermitian (u : ℝ) : (P.Z u).IsHermitian :=
  directions_hermitian X a (P.mem u)

def line : LineData d := expLine P.measurable P.hermitian P.bounded.choose_spec

theorem line_eq (u : ℝ) : P.line.P u = NormedSpace.exp (P.Z u) := rfl

variable (L : Set ℝ) (Y : ℝ → Space d) (hc : IsCompact L) (hd : Disjoint P.K L)
  (hm : Measurable Y) (hb : ∃ M : ℝ, ∀ u, ‖Y u‖ ≤ M)
  (ho : ∀ u ∉ L, Y u = 0)
  (hl : ∀ u, ∃ j : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1, Y u = s • siteVector X a j (fun _ => 1) u)

def append : PulseData X a where
  K := P.K ∪ L
  Z := P.Z + Y
  compact := P.compact.union hc
  measurable := P.measurable.add hm
  bounded := by
    obtain ⟨m,hm'⟩ := P.bounded
    obtain ⟨n,hn⟩ := hb
    exact ⟨m+n,fun u => (norm_add_le _ _).trans (add_le_add (hm' u) (hn u))⟩
  outside := by
    intro u hu
    rw [Pi.add_apply,P.outside u (fun h => hu (Or.inl h)),ho u (fun h => hu (Or.inr h)),add_zero]
  legal := by
    intro u
    rw [Pi.add_apply]
    by_cases h : u ∈ P.K
    · rw [ho u (Set.disjoint_left.mp hd h),add_zero]
      exact P.legal u
    · rw [P.outside u h,zero_add]
      exact hl u

theorem append_Z : (P.append L Y hc hd hm hb ho hl).Z = P.Z + Y := rfl

theorem append_K : (P.append L Y hc hd hm hb ho hl).K = P.K ∪ L := rfl

end PulseData
end LieMemory
