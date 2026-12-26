import QuantumCommon.JdCount
namespace QuantumCommon
variable {n i u P M b : ℕ}

theorem jdTree_lower (hm : 0 < M) (t : JdTree P M n i u) (hu : b*P < u) :
    P ≤ n ∧ (i < M ∨ 0 < b → u+P-1+(b+1)*M ≤ n+i) := by
  induction t generalizing b with
  | empty => omega
  | @exchange n u hn _ ih =>
    refine ⟨hn,?_⟩
    rintro (h|h)
    · omega
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.succ_mul] at hu
      have e := (ih (b := b) (by omega)).2 (.inl hm)
      rw [Nat.succ_mul (b+1)]
      omega
  | @read n i u hi _ _ hs hf =>
    have e := hf hu
    refine ⟨by omega,fun _ => ?_⟩
    by_cases hx : i+1 < M ∨ 0 < b
    · have := e.2 hx
      omega
    have hb : b = 0 := by omega
    subst b
    by_cases h : u = 0
    · simp only [h,Nat.zero_add,Nat.one_mul]
      omega
    have := (hs (b := 0) (by simp; omega)).2 (.inl hi)
    omega

theorem jdTree_band (hp : 0 < P) (hi : i ≤ M) (hl : b*P < u) (hu : u ≤ (b+1)*P)
    (hm : 0 < M) :
    JdTree P M n i u ↔
      (i=M ∧ b=0 ∧ P ≤ n) ∨ u+P-1+(b+1)*M ≤ n+i := by
  constructor
  · intro t
    obtain ⟨h,e⟩ := jdTree_lower hm t hl
    by_cases hx : i < M ∨ 0 < b
    · exact .inr (e hx)
    exact .inl ⟨by omega,by omega,h⟩
  · rintro (⟨rfl,rfl,h⟩|h)
    · simp only [Nat.zero_add,Nat.one_mul] at hu
      exact jdCount_full (h := 0) hp hm h (.inl hu)
    exact jdCount hp hi hu h

end QuantumCommon
