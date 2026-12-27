import NxSelectJunk

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped Kronecker
variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

scoped notation "SelectRows" => (fun {W R : Type} (H : R → Sq W) =>
  Matrix.of (fun (z : W × R) (x : W) => H (Prod.snd z) (Prod.fst z) x))

scoped notation "SelectAt" => (fun {W R : Type} [DecidableEq R] (a : R) (B : Sq W) =>
  SelectRows (fun r => ite (r = a) B 0))

omit [DecidableEq W] [DecidableEq R] in
theorem select_rows_gram (H : R → Sq W) :
    (SelectRows H)ᴴ * SelectRows H = ∑ i, (H i)ᴴ * H i := by
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq W] in
theorem select_at_gram (a : R) (B : Sq W) : (SelectAt a B)ᴴ * SelectAt a B = Bᴴ * B := by
  refine (select_rows_gram (fun r => if r = a then B else 0)).trans ?_
  rw [sum_eq_single a]
  · simp only [ite_true]
  · intro j _ hj
    rw [ite_eq_right hj,Matrix.mul_zero]
  simp

omit [DecidableEq W] [DecidableEq R] [Fintype R] in
theorem select_rows_mul (H : R → Sq W) (P : Sq W) :
    SelectRows H * P = SelectRows (fun r => H r * P) := by
  ext y x
  simp only [Matrix.mul_apply,of_apply]

omit [DecidableEq W] [Fintype R] in
theorem select_at_zero (a : R) (B P : Sq W) (hb : B * P = 0) :
    SelectAt a B * P = 0 := by
  refine (select_rows_mul (fun r => if r = a then B else 0) P).trans ?_
  ext ⟨y,r⟩ x
  by_cases h : r = a <;> simp [h,hb]

theorem select_merge (a : R) (H : R → Sq W) (B : CPMap W W)
    (he : (∑ i, (H i)ᴴ * H i) + B.krausSum = 1) :
    ∃ F : CPTPMap W (W × R), ∃ h : 0 < F.krausLen,
      F.kraus ⟨0,h⟩ = SelectRows H ∧
      ∀ i, i.val ≠ 0 → ∃ j, F.kraus i = SelectAt a (B.kraus j) := by
  let K := Fin.cases (motive := fun _ : Fin (B.krausLen+1) => Matrix (W × R) W ℂ)
    (SelectRows H) (fun i => SelectAt a (B.kraus i))
  have hk : ∑ i, (K i)ᴴ * K i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [K,Fin.cases_zero,Fin.cases_succ,select_rows_gram,select_at_gram]
    exact he
  refine ⟨⟨⟨B.krausLen+1,K⟩,hk⟩,Nat.succ_pos _,rfl,?_⟩
  exact Fin.cases (by simp) (fun i _ => ⟨i,rfl⟩)

end NoncommutingTargetRates
