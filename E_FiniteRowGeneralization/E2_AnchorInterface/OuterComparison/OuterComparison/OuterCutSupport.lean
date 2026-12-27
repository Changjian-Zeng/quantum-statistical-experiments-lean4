import OuterComparison.OuterCutProjection

/-! Within each group a single nonzero exterior row determines the support.
Empty groups and groups with only zero rows have projection zero. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

theorem outer_cut_support {I G τ : Type} [Fintype I] [DecidableEq I]
    {C : τ → Sq I} {P : Sq I} (g : τ → G) (hc : ∀ i, (C i).PosSemidef)
    (hp : ∀ i, P * C i = C i)
    (hs : ∀ i j, g i = g j → (C j).trace.re • C i = (C i).trace.re • C j)
    (ho : ∀ i j, g i ≠ g j → C i * C j = 0) :
    ∃ E : G → Sq I, (∀ a, (E a).IsHermitian) ∧ (∀ a, E a * E a = E a) ∧
      (∀ a b, a ≠ b → E a * E b = 0) ∧ (∀ a, P * E a = E a) ∧
      ∀ i, E (g i) * C i = C i := by
  classical
  have row (a : G) : ∃ F : Sq I, F.IsHermitian ∧ F * F = F ∧ P * F = F ∧
      (∀ i, g i = a → F * C i = C i) ∧
      (∀ A : Sq I, (∀ i, g i = a → A * C i = 0) → A * F = 0) := by
    by_cases h : ∃ j, g j = a ∧ C j ≠ 0
    · obtain ⟨j,hj,hn⟩ := h
      obtain ⟨F,t,_,hf,ef,fix,dom,_⟩ := sector_support (hc j)
      have transfer := fun {A : Sq I} => domain_fix (E := A) hf (hc j) ⟨t,dom⟩
      refine ⟨F,hf.1,ef,transfer (hp j),?_,?_⟩
      · intro i hi
        have ht : (C j).trace.re ≠ 0 := fun eq =>
          hn ((hc j).trace_eq_zero_iff.mp
            (Complex.ext eq (Complex.nonneg_iff.mp (hc j).trace_nonneg).2.symm))
        apply smul_right_injective _ ht
        dsimp only
        rw [← Matrix.mul_smul,hs i j (hi.trans hj.symm),Matrix.mul_smul,fix]
      · intro A hA
        have f : (1-A) * F = F := transfer (by
          rw [Matrix.sub_mul,Matrix.one_mul,hA j hj,sub_zero])
        rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_self] at f
    · refine ⟨0,conjTranspose_zero,Matrix.zero_mul _,Matrix.mul_zero _,?_,fun A _ => Matrix.mul_zero A⟩
      intro i hi
      rw [Matrix.zero_mul]
      exact (not_ne_iff.mp fun hn => h ⟨i,hi,hn⟩).symm
  choose E he ee pe hit kill using row
  refine ⟨E,he,ee,?_,pe,fun i => hit _ i rfl⟩
  intro a b hab
  apply kill b
  intro j hj
  have h := congrArg Matrix.conjTranspose (kill a (C j) fun i hi =>
    ho j i fun e => hab (hi.symm.trans (e.symm.trans hj)))
  rwa [conjTranspose_mul,(he a).eq,(hc j).1.eq,conjTranspose_zero] at h

end QuantumCommon
