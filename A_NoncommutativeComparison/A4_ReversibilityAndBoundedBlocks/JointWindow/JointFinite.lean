import JointExtent

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {h d f p q e : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}

theorem line_register (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (blocks : PlainBlocks X Y p q e)
    (reach : ∀ n m : ℕ, q*m ≤ p*n → ∃ b, ∃ A : Fin h → Space b,
      (∀ i, IsFaithfulState (A i)) ∧ ∃ k, WithRegister X Y A n m k)
    (t : ℕ) :
    ∃ (b : ℕ) (A : Fin h → Space b) (C : ℝ), 0 < C ∧ (∀ i, IsFaithfulState (A i)) ∧
      ∀ n m : ℕ, p*n = q*m+t →
        ∃ k, WithRegister X Y A n m k ∧ (k:ℝ) ≤ C*((n:ℝ)+1)^e := by
  classical
  by_cases live : ∃ n m : ℕ, p*n = q*m+t
  · obtain ⟨m₀,base⟩ := Nat.find_spec live
    let n₀ := Nat.find live
    obtain ⟨b,A,ha,k₀,F⟩ := reach n₀ m₀ ((Nat.le_add_right _ _).trans base.ge)
    obtain ⟨B,hB,plain⟩ := blocks
    have pos : 0 < k₀ := F.1
    refine ⟨b,A,k₀*B,by positivity,ha,fun n m point => ?_⟩
    have le : n₀ ≤ n := Nat.find_min' live ⟨m,point⟩
    obtain ⟨L,rfl,rfl⟩ := line_increment hp hq hc base point le
    obtain ⟨j,hj,G,est⟩ := plain L
    refine ⟨k₀*j,register_appendable X Y A F G hj,?_⟩
    rw [Nat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine est.trans ?_
    gcongr
    exact Nat.le_add_left _ _
  obtain ⟨b,A,ha,_⟩ := reach 0 0 (by simp)
  exact ⟨b,A,1,zero_lt_one,ha,fun n m point => (live ⟨n,m,point⟩).elim⟩

theorem finite_registers (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (blocks : PlainBlocks X Y p q e)
    (reach : ∀ n m : ℕ, q*m ≤ p*n → ∃ b, ∃ A : Fin h → Space b,
      (∀ i, IsFaithfulState (A i)) ∧ ∃ k, WithRegister X Y A n m k)
    (D : ℕ) :
    ∃ (b : Fin (D+1) → ℕ) (A : ∀ t, Fin h → Space (b t)) (C : ℝ),
      0 < C ∧ (∀ t i, IsFaithfulState (A t i)) ∧
      ∀ (t : Fin (D+1)) (n m : ℕ), p*n = q*m+t.val →
        ∃ k, WithRegister X Y (A t) n m k ∧ (k:ℝ) ≤ C*((n:ℝ)+1)^e := by
  classical
  choose b A C H using fun t : Fin (D+1) => line_register hp hq hc blocks reach t.val
  have pos (t) : 0 < C t := (H t).1
  refine ⟨b,A,∑ t, C t,Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty,
    fun t => (H t).2.1,fun t n m point => ?_⟩
  obtain ⟨k,F,est⟩ := (H t).2.2 n m point
  have le : C t ≤ ∑ i, C i :=
    Finset.single_le_sum (f := C) (fun i _ => (pos i).le) (Finset.mem_univ t)
  exact ⟨k,F,est.trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

theorem window_registers (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (blocks : PlainBlocks X Y p q e)
    (reach : ∀ n m : ℕ, q*m ≤ p*n → ∃ b, ∃ A : Fin h → Space b,
      (∀ i, IsFaithfulState (A i)) ∧ ∃ k, WithRegister X Y A n m k)
    (D : ℕ) :
    ∃ (b : Fin (D+1) → ℕ) (A : ∀ t, Fin h → Space (b t)) (C : ℝ),
      0 < C ∧ (∀ t i, IsFaithfulState (A t i)) ∧
      ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
        ∃ (t : Fin (D+1)) (k : ℕ), t.val = p*n-q*m ∧
          WithRegister X Y (A t) n m k ∧ (k:ℝ) ≤ C*((n:ℝ)+1)^e := by
  obtain ⟨b,A,C,hC,ha,all⟩ := finite_registers hp hq hc blocks reach D
  refine ⟨b,A,C,hC,ha,fun n m lo hi => ?_⟩
  let t : Fin (D+1) := ⟨p*n-q*m,by omega⟩
  obtain ⟨k,F,est⟩ := all t n m (Nat.add_sub_of_le lo).symm
  exact ⟨t,k,rfl,F,est⟩

end LieMemory
