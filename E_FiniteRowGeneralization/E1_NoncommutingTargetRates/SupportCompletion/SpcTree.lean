import SpcPath

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] {m : ℕ}
abbrev Paths (T : Type) (m : ℕ) := Fin m → Unit ⊕ T

omit [Fintype D] in
theorem tree_sum {K : Type} [Fintype K]
    (F : K → Sq D) (hf : ∑ a, F a = 1)
    (B : K → (Fin m → K) → Fin m → Sq D)
    (hb : ∀ a, ∑ w, SlotTensor (B a w) = 1) :
    ∑ w : Fin (m+1) → K, SlotTensor (Fin.cons (F (w 0)) (B (w 0) (fun j => w j.succ))) = 1 := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => K)).sum_comp,Fintype.sum_prod_type]
  ext x y
  have ex : x = y ↔ x 0 = y 0 ∧ (fun j : Fin m => x j.succ) = (fun j => y j.succ) := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    rintro ⟨h,g⟩
    funext j
    cases j using Fin.cases with
    | zero => exact h
    | succ t => exact congrFun g t
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Matrix.sum_apply,Matrix.of_apply,
    Fin.prod_univ_succ,← Finset.mul_sum]
  have h (a : K) := congrArg (fun M : Sq (Fin m → D) => M (fun j => x j.succ)
    (fun j => y j.succ)) (hb a)
  simp only [Matrix.sum_apply,Matrix.of_apply] at h
  simp only [h,← Finset.sum_mul,← Matrix.sum_apply,hf]
  simp [Matrix.one_apply,ex]
  split_ifs <;> simp_all

theorem adaptive (P : T → Sq D) (hp : ∀ i, P i * P i = P i) :
    ∃ R : Finset T → Unit ⊕ T → Sq D, ∀ (m : ℕ) (c : T → ℕ),
    ∃ A : Paths T m → Fin m → Sq D,
    (∑ w, SlotTensor (A w)) = 1 ∧ (∀ w, validWord P c (A w)) ∧
    ∀ w j, ∃ s a, A w j = R s a := by
  choose R hs h1 h2 h3 using slot_split P hp
  refine ⟨R,?_⟩
  intro n
  induction n with
  | zero =>
    intro c
    refine ⟨fun _ => Fin.elim0,?_,?_,fun _ j => Fin.elim0 j⟩
    · ext x y
      simp [Matrix.one_apply,Subsingleton.elim x y]
    intro _
    refine ⟨fun _ => 0,fun i => ?_⟩
    by_cases hi : 0 < c i
    · right
      refine ⟨?_,fun j => Fin.elim0 j⟩
      simpa using (hi.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (mem_univ i)))
    left
    omega
  | succ n ih =>
    intro c
    let s := univ.filter fun i => 0 < c i
    choose B hb hv hm using fun a => ih (decAt c a)
    refine ⟨fun w => Fin.cons (R s (w 0)) (B (w 0) (fun j => w j.succ)),tree_sum _ (hs s) B hb,?_,?_⟩
    · intro w
      refine valid_cons P c (w 0) _ _ (hv _ _) ?_ ?_ ?_
      · intro e i hi
        rw [e]
        exact h1 s i (by simp [s,hi])
      · intro i e
        rw [e]
        exact h2 s i
      intro i e hi
      rw [e]
      exact h3 s i (by simp [s,hi])
    intro w j
    cases j using Fin.cases with
    | zero => exact ⟨s,w 0,rfl⟩
    | succ j =>
      simp only [Fin.cons_succ]
      exact hm _ _ _

end SupportCompletion
