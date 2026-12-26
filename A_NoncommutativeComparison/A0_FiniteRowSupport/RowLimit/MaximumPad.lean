import MaximumScale
import MaskProbe

noncomputable section
namespace RowMaximum
open QuantumCommon RowLists ListSpectrum RowCompare RowTransform Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {T : Type} {X : Table T}
open RowMask RowSpectrum Real
open PositiveCharacters (Strict)
namespace Scale
variable (p : Scale X)

def level (v : Letter X) := max 0 (p.reading (state (single v)))

theorem nonnegative (v : Letter X) : 0 ≤ p.level v := le_max_left _ _

theorem cap_pad {J : Type} [Fintype J] {d : ℝ} (hd : 0 ≤ d) (v : J → Letter X) :
    p.reading (state (padded v)) ≤ d ↔ ∀ j, p.level (v j) ≤ d := by
  revert v
  refine Fintype.induction_empty_option (P := fun K _ => ∀ v : K → Letter X,
    p.reading (state (padded v)) ≤ d ↔ ∀ j, p.level (v j) ≤ d) ?_ ?_ ?_ J
  · intro K L inst e h v
    let := Fintype.ofEquiv L e.symm
    have eq : state (padded (v ∘ e)) = state (padded v) := by
      refine relabel_eq (Equiv.optionCongr e) fun i j => ?_
      cases j <;> rfl
    rw [← eq,h]
    exact ⟨fun a j => by simpa using a (e.symm j),fun a j => a (e j)⟩
  · intro v
    have e : state (padded v) = state (atom X) := by
      refine relabel_eq (Equiv.ofUnique (Option PEmpty) Unit) fun i j => ?_
      cases j with
      | none => rfl
      | some k => exact PEmpty.elim k
    rw [e]
    exact iff_of_true (p.reading_one.trans_le hd) (fun k => PEmpty.elim k)
  intro K inst h v
  have e := congrArg p.reading (split_pad v)
  rw [p.reading_add,p.reading_add,p.reading_one] at e
  rw [show p.reading (state (padded v)) ≤ d ↔ max (p.reading (state (padded v))) 0 ≤ d by
    simp [max_le_iff,hd],e,max_le_iff,h]
  constructor
  · rintro ⟨a,b⟩ (_|k)
    · exact max_le hd a
    · exact b k
  · exact fun k => ⟨(max_le_iff.mp (k none)).2,fun j => k (some j)⟩

theorem cap {d : ℝ} (hd : 0 ≤ d) (A : ArrayTable X) :
    p.reading (state A) ≤ d ↔ ∀ j, p.level (atIndex A j) ≤ d := by
  have e := p.cap_pad hd (atIndex A)
  rwa [at_pad,p.reading_add,p.reading_one,max_le_iff,and_iff_right hd] at e

theorem level_one : p.level 1 = 0 := by
  have e : state (single (1 : Letter X)) = 1 + 1 := at_pad (atom X)
  rw [level,e,p.reading_add,p.reading_one,max_self,max_self]

theorem level_add (x y : Letter X) : p.level (x+y) ≤ max (p.level x) (p.level y) := by
  have h := (p.nonnegative x).trans (le_max_left (p.level x) (p.level y))
  refine max_le h ((p.reading_mono (reaches_pair x y)).trans ((p.cap_pad h _).mpr ?_))
  rintro (_|_)
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem level_mul (x y : Letter X) : p.level (x*y) ≤ p.level x + p.level y := by
  have h := add_nonneg (p.nonnegative x) (p.nonnegative y)
  refine ((p.cap h (RowCompare.join (single x) (single y))).mp ?_ (some (),some ()) : _)
  change p.reading (state (single x) * state (single y)) ≤ _
  rw [p.reading_mul]
  exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem level_cut (v : Letter X) : p.level (cut v) = 0 := by
  let x := cut v
  have h := p.nonnegative x
  have a : p.reading (state (single x) * state (single x)) ≤ p.level x := by
    refine (p.cap h (RowCompare.join (single x) (single x))).mpr ?_
    rintro ⟨(_|_),(_|_)⟩
    · change p.level (1*1) ≤ p.level x
      rwa [Letter.one_mul,p.level_one]
    · change p.level (1*x) ≤ p.level x
      rw [Letter.one_mul]
    · change p.level (x*1) ≤ p.level x
      rw [Letter.mul_one]
    · change p.level (cut v*cut v) ≤ p.level (cut v)
      rw [cut_idem]
  rw [p.reading_mul] at a
  change p.level x = 0
  unfold level at a ⊢
  rcases le_total 0 (p.reading (state (single x))) with b|b
  · rw [max_eq_right b] at a ⊢
    linarith
  exact max_eq_left b

end Scale
end RowMaximum