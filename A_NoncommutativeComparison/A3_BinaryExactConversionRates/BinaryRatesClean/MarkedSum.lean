import InsertSum
import SignedSplit
import RecurrenceSum
import PathMoment

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem fixed_sum (χ : Character) (l : List β) (h : l.Nodup) (α : Type)
    [Fintype α] [DecidableEq α] :
    (∑ σ : Perm α, parity σ * χ.val (joined l (Equiv.optionCongr σ))) =
      ((Fintype.card α).factorial : ℂ) *
        (moment χ (l.length+1) * altValue χ (Fintype.card α)) := by
  have nz : ((Fintype.card α).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← alt_card χ α,mul_left_comm,mul_inv_cancel_left₀ nz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  obtain ⟨e,b⟩ := mark_separate l σ
  rw [← χ.move e b,χ.split,path_moment χ l h,mul_left_comm]

theorem marked_sum (χ : Character) (n : ℕ) (l : List β) (h : l.Nodup)
    (α : Type) [Fintype α] [DecidableEq α] (hn : Fintype.card α = n) :
    joinedValue χ l α = expansion χ l.length n := by
  induction n generalizing α β with
  | zero =>
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    rw [joinedValue, signed_split (fun π => χ.val (joined l π)),fixed_sum χ l h α,
      hn,expansion_zero]
    simp
  | succ n ih =>
    have step (a : α) :
        (∑ σ : Perm α, parity σ * χ.val (joined l (swap none (some a) * optionCongr σ))) =
          (n.factorial : ℂ) * expansion χ (l.length+1) n := by
      have k : Fintype.card {i : α // i ≠ a} = n :=
        Nat.succ.inj ((rem_card a).trans hn)
      rw [insert_sum, ih (extendMark l) (extend_nodup l h) _ k,extend_length,k]
    rw [joinedValue, signed_split (fun π => χ.val (joined l π)),fixed_sum χ l h α]
    simp only [step,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn]
    rw [scale_step,expansion_succ]

theorem character_newton (χ : Character) (n : ℕ) :
    ((n:ℂ)+1) * altValue χ (n+1) =
      ∑ k ∈ Finset.range (n+1), (-1:ℂ)^k * moment χ (k+1) * altValue χ (n-k) := by
  rw [← joined_start,marked_sum χ n [] (List.nodup_nil) (Fin n) (Fintype.card_fin _)]
  simp only [expansion,List.length_nil,zero_add]

end TraceStates
#print axioms TraceStates.fixed_sum
#print axioms TraceStates.marked_sum
#print axioms TraceStates.character_newton
