import QuantumCommon.JdInitialProjection

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {k : ℕ}

theorem jdInitial_pair (ha : A.IsHermitian) (he : A*A = A)
    (hb : B.IsHermitian) (hf : B*B = B) (hc : A*B = B*A) :
    (A*B).IsHermitian ∧ (A*B)*(A*B) = A*B ∧ 1-A*B ≤ 1-A+(1-B) := by
  have hd : (A*B) * (A*B) = A*B := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc B,← hc,Matrix.mul_assoc A B,hf,
      ← Matrix.mul_assoc,he]
  have hg := ((sub_nonneg.mpr (jdPositive_proj hb hf).2).posSemidef.mul_mul_conjTranspose_same
    (1-A)).nonneg
  rw [conjTranspose_sub,conjTranspose_one,ha.eq] at hg
  have ht : (1-A)*(1-B)*(1-A) = 1-A+(1-B)-(1-A*B) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      ← hc,he]
    rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,he]
    abel
  rw [ht] at hg
  exact ⟨by rw [Matrix.IsHermitian,conjTranspose_mul,ha.eq,hb.eq,hc],hd,sub_nonneg.mp hg⟩

theorem jdInitial_comm (P : Fin k → Sq I) (h : ∀ i, A * P i = P i * A) :
    A * (List.ofFn P).prod = (List.ofFn P).prod * A := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,← Matrix.mul_assoc,h,Matrix.mul_assoc,
      ih _ (fun i => h i.succ),Matrix.mul_assoc]

/-- For commuting projections the union estimate is automatic, including the
    empty product. No separate hypothesis identifying a common subspace is used. -/
theorem jdInitial_product (P : Fin k → Sq I) (hp : ∀ i, (P i).IsHermitian)
    (he : ∀ i, P i * P i = P i) (hc : ∀ i j, P i * P j = P j * P i) :
    let B := (List.ofFn P).prod
    B.IsHermitian ∧ B * B = B ∧ (∀ i, P i * B = B) ∧ 1-B ≤ ∑ i, (1-P i) := by
  induction k with
  | zero => simp
  | succ n ih =>
    let T := fun i : Fin n => P i.succ
    obtain ⟨hb,hf,hd,hs⟩ := ih T (fun i => hp i.succ) (fun i => he i.succ)
      (fun i j => hc i.succ j.succ)
    have hg := jdInitial_comm (A := P 0) T (fun i => hc 0 i.succ)
    obtain ⟨h₁,h₂,h₃⟩ := jdInitial_pair (hp 0) (he 0) hb hf hg
    rw [List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ]
    refine ⟨h₁,h₂,?_,h₃.trans (add_le_add le_rfl hs)⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [← Matrix.mul_assoc,he]
    | succ i =>
      rw [← Matrix.mul_assoc,hc i.succ 0,Matrix.mul_assoc]
      exact congrArg (fun x => P 0 * x) (hd i)

theorem jdInitial_meet (P : Fin k → Sq I) (hk : 1 ≤ k)
    (hp : ∀ i, (P i).IsHermitian) (he : ∀ i, P i * P i = P i)
    (hc : ∀ i j, P i * P j = P j * P i) :
    JdSector (List.ofFn P).prod ((k:ℝ)⁻¹ • (1+∑ i,P i)) (1+(k:ℝ)⁻¹) := by
  obtain ⟨hb,hf,hd,hs⟩ := jdInitial_product P hp he hc
  exact jdInitial_projection P hk hb hf (fun i => (jdPositive_proj (hp i) (he i)).1) hd hs

end QuantumCommon
