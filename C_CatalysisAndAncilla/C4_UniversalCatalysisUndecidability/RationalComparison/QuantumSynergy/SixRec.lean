import QuantumSynergy.SixCode
import QuantumSynergy.TripleOps
import QuantumSynergy.TotalSearch

/-! Computable triple entries with fixed generators and a variable target. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

variable {s : ℕ}

private abbrev Target := Matrix (Fin 6) (Fin 6) ℚ

private def Entry (f : Target → ℚ) : Prop :=
  (∃ c, ∀ T, f T = c) ∨ ∃ i j, ∀ T, f T = (1 / 100 : ℚ) * T i j

private theorem fixed_entry {f : Target → ℚ} (h : ∀ T, f T = f 0) : Entry f :=
  Or.inl ⟨f 0, h⟩

private theorem edge (g : Fin s → Target) (x : SlotIdx s) :
    Entry (fun T => SixBlocks.gram g T 1 5 x (0 : Fin 1)) := by
  rcases x with ⟨k,r,c⟩ | i
  · change Entry (fun T => (1 / 100 : ℚ) * (if k.val = 0 then T c r else 0))
    by_cases h : k.val = 0
    · exact Or.inr ⟨c, r, fun T => by simp [h]⟩
    · exact Or.inl ⟨0, fun T => by simp [h]⟩
  · fin_cases i <;> exact fixed_entry (fun _ => rfl)

set_option maxHeartbeats 900000 in
private theorem entry_shape (g : Fin s → Target) (i j : Fin 6)
    (x : BlockSpace s i) (y : BlockSpace s j) :
    Entry (fun T => SixBlocks.gram g T i j x y) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact fixed_entry (fun _ => rfl)
    | exact edge g x
    | exact edge g y

theorem gram_rec {α : Type} [Primcodable α] {s : ℕ}
    (g : Fin s → Matrix (Fin 6) (Fin 6) ℚ)
    (T : α → Fin 6 → Fin 6 → Triple) (ht : Computable T) :
    ∃ G : α → Fin (144*s+10) → Fin (144*s+10) → Triple, Computable G ∧
      ∀ x i j, value (G x i j) = sixCode g (Matrix.of (fun i j => value (T x i j))) i j := by
  let A (x : α) : Target := Matrix.of fun i j => value (T x i j)
  have pick (i j : Fin (144*s+10)) :
      ∃ f : α → Triple, Computable f ∧ ∀ x, value (f x) = sixCode g (A x) i j := by
    let p := labelIndex s i
    let q := labelIndex s j
    rcases entry_shape g p.1 q.1 p.2 q.2 with ⟨c,h⟩ | ⟨a,b,h⟩
    · obtain ⟨v,hv⟩ := value_surjective c
      exact ⟨fun _ => v, Computable.const v, fun x => hv.trans (h (A x)).symm⟩
    · obtain ⟨v,hv⟩ := value_surjective (1 / 100)
      have get : Computable (fun x => T x a b) :=
        Computable.fin_app.comp (Computable.fin_app.comp ht (Computable.const a))
          (Computable.const b)
      refine ⟨fun x => ttimes v (T x a b), prim_times.to_comp.comp (Computable.const v) get, ?_⟩
      intro x
      rw [value_times, hv]
      exact (h (A x)).symm
  choose f hf eq using pick
  exact ⟨fun x i j => f i j x, finite_vector fun i => finite_vector fun j => hf i j,
    fun x i j => eq i j x⟩

end QuantumSynergy
