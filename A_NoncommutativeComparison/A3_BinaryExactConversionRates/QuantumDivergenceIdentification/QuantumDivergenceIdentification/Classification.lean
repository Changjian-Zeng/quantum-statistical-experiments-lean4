import QuantumDivergenceIdentification.States
import NestRatePhysical
import SupportRateMeet

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open ArcRates WordFixed

def profile (x : Rows) : Profile :=
  (x.val 0 = x.val 1,
   LinearMap.range (x.val 0).mulVecLin ≤ LinearMap.range (x.val 1).mulVecLin,
   LinearMap.range (x.val 1).mulVecLin ≤ LinearMap.range (x.val 0).mulVecLin,
   HasMeet x.val, x.val 0 * x.val 1 ≠ 0)

theorem admissible (x : Rows) : valid (profile x) := by
  refine ⟨fun h => ?_,?_,meet_overlap x.state⟩
  · change x.val 0 = x.val 1 at h
    simp [profile,h]
  · rintro (h|h)
    · exact meet_of_sub_rev x.state h
    · exact meet_of_sub x.state h

theorem profile_moves (x y : Rows) :
    PairTests x.val y.val ↔ profile x ≤ profile y := by
  constructor
  · exact fun h => ⟨h.1,h.2.1 0 1,h.2.1 1 0,h.2.2.2,h.2.2.1⟩
  intro h
  refine ⟨h.1,?_,h.2.2.2.2,h.2.2.2.1⟩
  intro i j e
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h.2.1 e
  · exact h.2.2.1 e
  · exact le_rfl

theorem reach (x y : Rows) :
    place y ∈ physicalOrder.domain (place x) ↔ profile x ≤ profile y :=
  (domain_pair x.state y.state).trans (profile_moves x y)

theorem preparation (x y : Rows) :
    belongs (profile y) (shape (profile x)) ↔
      ∃ n : ℕ, ∃ Φ : CPTPMap (Fin n → x.D) y.D, ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (x.val i) n) = y.val i :=
  ((reach x y).trans (profile_iff (admissible x) (admissible y))).symm.trans
    (block_characterization x y)

theorem seven_domains {f : Rows → ℝ≥0∞} (d : Physical f) :
    ∃ x : Rows, ∀ y, f y ≠ ⊤ ↔ belongs (profile y) (shape (profile x)) := by
  obtain ⟨g,h,e⟩ := descend d
  obtain ⟨x,hx⟩ := principal physicalOrder place profile place_surj reach h
  refine ⟨x,fun y => ?_⟩
  rw [← e,hx,profile_iff (admissible x) (admissible y)]

theorem realized_domain (x : Rows) : ∃ f, Physical f ∧
    ∀ y, f y ≠ ⊤ ↔ belongs (profile y) (shape (profile x)) := by
  obtain ⟨g,h,e⟩ := realize physicalOrder (place x)
  refine ⟨_,lift_physical h,fun y => ?_⟩
  rw [e,reach,profile_iff (admissible x) (admissible y)]

theorem orthogonal_zero {f : Rows → ℝ≥0∞} (d : Physical f) (x : Rows)
    (ho : x.val 0 * x.val 1 = 0) (hf : f x ≠ ⊤) : f = 0 := by
  obtain ⟨g,h,e⟩ := descend d
  have all (y : Rows) : f y ≤ f x := by
    have m := (blocks x.state y.state 1 1).mpr (orthogonal_blocks x.state y.state ho 1 1 one_pos)
    rw [one_smul,one_smul] at m
    rw [← e,← e]
    exact h.mono m
  have q := all (x.product x)
  rw [d.tensor] at q
  have z : f x ≤ 0 := by
    apply (ENNReal.add_le_add_iff_left hf).mp
    simpa using q
  exact funext fun y => le_antisymm ((all y).trans z) bot_le

end QuantumDivergenceIdentification
