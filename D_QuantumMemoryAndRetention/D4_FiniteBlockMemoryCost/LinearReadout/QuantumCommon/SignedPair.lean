import QuantumCommon.CriticalFamily
import QuantumCommon.SpanConst

/-! The pair bound cannot be reduced, even with pure targets. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem two_critical {a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b) :
    ∃ (X : Bool → Matrix (Fin a) (Fin a) ℂ) (Y : Bool → Matrix (Fin b) (Fin b) ℂ),
      CriticalFamily X Y ∧ ∀ i, (Y i).rank ≤ 1 := by
  let i : Fin b := ⟨0,by omega⟩
  let j : Fin b := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let f : Bool → Fin b := fun t => if t then j else i
  let X : Bool → Matrix (Fin a) (Fin a) ℂ := fun _ => single ⟨0,ha⟩ ⟨0,ha⟩ 1
  let Y : Bool → Matrix (Fin b) (Fin b) ℂ := fun t => single (f t) (f t) 1
  have valid {n : ℕ} (k : Fin n) : IsQuantumState (single k k (1:ℂ)) :=
    ⟨by simpa using Matrix.posSemidef_self_mul_conjTranspose (single k k (1:ℂ)),
     Matrix.trace_single_eq_same _ _⟩
  have hx : ∀ t, IsQuantumState (X t) := fun _ => valid _
  have hy : ∀ t, IsQuantumState (Y t) := fun _ => valid _
  refine ⟨X,Y,⟨hx,hy,?_,?_⟩,?_⟩
  · intro hp
    have he := ((prepared_iff_tests hx hy).mp hp).1 false true rfl
    have he' := congrArg (fun A : Matrix (Fin b) (Fin b) ℂ => A i i) he
    simp [Y,f,Matrix.single_apply,hij.symm] at he'
  · intro U hu
    have hs : ∃ t : Bool, ∀ u : ↥U, u.val = t := by
      by_cases ht : true ∈ U
      · have hf : false ∉ U := fun h => hu (Set.eq_univ_of_forall (by
          intro t
          cases t
          · exact h
          · exact ht))
        refine ⟨true, ?_⟩
        rintro ⟨_|_,h⟩
        · exact (hf h).elim
        · rfl
      · refine ⟨false,?_⟩
        rintro ⟨_|_,h⟩
        · rfl
        · exact (ht h).elim
    obtain ⟨t,ht⟩ := hs
    have he : (fun u : ↥U => Y u) = fun _ => Y t := funext fun u => congrArg Y (ht u)
    rw [he]
    exact prepared_constant (X := fun i : ↥U => X i) (fun u => hx u) (Y t) (hy t)
  · intro t
    have he : Y t = single (f t) () (1 : ℂ) * single () (f t) (1 : ℂ) := by
      rw [single_mul_single_same, one_mul]
    rw [he]
    apply (rank_mul_le_left _ _).trans
    simpa using rank_le_card_width (single (f t) () (1 : ℂ))

end QuantumCommon
