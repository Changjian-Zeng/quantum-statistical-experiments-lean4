import QuantumSynergy.TripleOps
import MultiHypCatalysis.SixHypUndecidability

/-! Matrix multiplication on a fixed finite array of rational codes.
Every output entry is obtained by a fixed number of additions and
multiplications, independently of the input denominators. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

namespace RotationCodes

abbrev Table := Fin 6 → Fin 6 → Triple

def decode (A : Table) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j => value (A i j)

theorem represent (A : Matrix (Fin 6) (Fin 6) ℚ) : ∃ t : Table, decode t = A := by
  choose t ht using fun i j => value_surjective (A i j)
  exact ⟨t, Matrix.ext fun i j => ht i j⟩

private theorem finite_map {α β : Type} [Primcodable α] [Primcodable β]
    {n : ℕ} {f : α → Fin n → β} (hf : ∀ i, Primrec (fun a => f a i)) : Primrec f := by
  exact (Primrec.vector_get'.comp (Primrec.vector_ofFn hf)).of_eq fun a => by
    funext i
    simp

private theorem cell (i j : Fin 6) : Primrec (fun t : Table => t i j) := by
  exact Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)) (Primrec.const j)

private theorem partial_cell (i j : Fin 6) (s : Finset (Fin 6)) :
    ∃ f : Table × Table → Triple, Primrec f ∧
      ∀ x, value (f x) = ∑ k ∈ s, value (x.1 i k) * value (x.2 k j) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := value_surjective 0
    exact ⟨fun _ => z, Primrec.const _, fun _ => by simp [hz]⟩
  | @insert k s hk ih =>
    obtain ⟨f,hf,vf⟩ := ih
    refine ⟨fun x => tplus (ttimes (x.1 i k) (x.2 k j)) (f x), ?_, fun x => ?_⟩
    · exact prim_plus.comp (prim_times.comp
        ((cell i k).comp Primrec.fst) ((cell k j).comp Primrec.snd)) hf
    · rw [value_plus, value_times, vf, Finset.sum_insert hk]

theorem multiplication : ∃ mul : Table → Table → Table, Primrec₂ mul ∧
    ∀ A B, decode (mul A B) = decode A * decode B := by
  choose f hf eq using fun i j => partial_cell i j Finset.univ
  refine ⟨fun A B i j => f i j (A,B), Primrec₂.mk ?_, ?_⟩
  · exact finite_map fun i => finite_map fun j => hf i j
  · intro A B
    ext i j
    exact eq i j (A,B)

end RotationCodes
end QuantumSynergy
