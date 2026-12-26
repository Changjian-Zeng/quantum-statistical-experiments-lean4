import Mathlib.Computability.Partrec

namespace QuantumSynergy
open Encodable

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Choose a satisfying finite code using a total search of a decidable
relation. Only the existence proof, not an oracle, supplies termination. -/
theorem effective_selection (p : α → β → Bool) (test : Computable₂ p)
    (total : ∀ x, ∃ y, p x y = true) :
    ∃ f : α → β, Computable f ∧ ∀ x, p x (f x) = true := by
  let trial (x : α) (n : ℕ) : Option β :=
    (decode (α := β) n).bind fun y => cond (p x y) (some y) none
  have computable_trial : Computable₂ trial := by
    apply Computable₂.mk
    exact Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.cond (test.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂
  have dom (x : α) : (Nat.rfindOpt (trial x)).Dom := by
    obtain ⟨y,good⟩ := total x
    apply Nat.rfindOpt_dom.mpr
    exact ⟨encode y, y, by simp [trial, good]⟩
  let f := fun x => (Nat.rfindOpt (trial x)).get (dom x)
  have hit (x) : f x ∈ Nat.rfindOpt (trial x) := ⟨dom x,rfl⟩
  refine ⟨f,(Partrec.rfindOpt computable_trial).of_eq_tot hit,fun x => ?_⟩
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (hit x)
  unfold trial at hn
  cases e : decode (α := β) n with
  | none => simp [e] at hn
  | some y =>
    cases h : p x y with
    | false => simp [e,h] at hn
    | true =>
      have same : y = f x := by simpa [e,h] using hn
      exact same ▸ h

theorem finite_vector {n : ℕ} {f : α → Fin n → β}
    (hf : ∀ i, Computable (fun a => f a i)) : Computable f := by
  exact (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq fun a => by
    funext i
    simp

end QuantumSynergy
