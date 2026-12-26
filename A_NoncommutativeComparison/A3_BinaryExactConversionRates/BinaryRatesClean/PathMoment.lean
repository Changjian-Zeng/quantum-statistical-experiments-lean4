import SlotCharacter
import PathSplit

noncomputable section
namespace TraceStates
open SingleSign

theorem path_moment (χ : Character) {α : Type} [Fintype α] [DecidableEq α]
    (l : List α) (h : l.Nodup) : χ.val (pathSwap l) = moment χ (l.length+1) := by
  obtain ⟨e,he⟩ := path_split l h
  have a := χ.move e he
  rw [χ.split, χ.unit, mul_one] at a
  exact a.symm

theorem extend_nodup {α : Type} (l : List α) (h : l.Nodup) : (extendMark l).Nodup := by
  rw [extendMark, List.nodup_cons]
  exact ⟨by simp, h.map (fun _ _ e => Option.some.inj e)⟩

theorem extend_length {α : Type} (l : List α) : (extendMark l).length = l.length+1 := by
  simp [extendMark]

end TraceStates

#print axioms TraceStates.path_moment
#print axioms TraceStates.extend_nodup
#print axioms TraceStates.extend_length
