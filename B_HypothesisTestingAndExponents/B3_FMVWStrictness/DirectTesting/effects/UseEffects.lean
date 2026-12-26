import client.UseReadback

/-! A fixed interior parameter for every tensor length and every finite
measurement. The support assertion is separate from totalized division. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m n : ℕ} {M B : Space m} {I : Type} [Fintype I]

def tensorRead (P : I → Space (m^n)) (X : Space m) (i : I) : ℝ :=
  expectation (matTensorPow X n) (P i)

omit [Fintype I] in
theorem tensor_read_trial (P : I → Space (m^n)) (pp : ∀ i, (P i).PosSemidef) (i : I) :
    Trial m n (fun X => tensorRead (m := m) (n := n) P X i) :=
  ⟨P i,pp i,fun _ _ => rfl⟩

theorem tensor_read_sum (P : I → Space (m^n)) (sum : ∑ i, P i = 1) (X : Space m) :
    ∑ i, tensorRead (m := m) (n := n) P X i = (X.trace^n).re := by
  unfold tensorRead expectation
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,sum,Matrix.mul_one,matTensorPow_trace]

theorem all_tensor_measurements (pb : B.PosSemidef)
    (dom : M ∈ bareRegion (flatStates m ∪ {B}))
    (ht : 1 < M.trace.re) (off : M ∉ bareRegion {B}) :
    ∃ h ∈ Ioo (0:ℝ) 1, ∀ (n : ℕ) (J : Type) [Fintype J] (P : J → Space (m^n)),
      (∀ i, (P i).PosSemidef) → (∑ i, P i) = 1 →
      let x := tensorRead (m := m) (n := n) P M
      let b := tensorRead (m := m) (n := n) P B
      (∀ i, b i = 0 → x i = 0) ∧
        ∑ i, (x i / (b i ^ h)) ^ ((1:ℝ) / (1 - h)) ≤ 1 := by
  classical
  obtain ⟨h,hi,power⟩ := single_power_interior pb dom ht off
  refine ⟨h,hi,?_⟩
  intro n J _ P pp sum x b
  let pos := fun i => 0 < x i
  let f := fun (i : Subtype pos) X => tensorRead (m := m) (n := n) P X i.val
  have norm (X) (hx : X ∈ flatStates m) : ∑ i, f i X ≤ 1 := by
    have u := Fintype.sum_subtype_add_sum_subtype pos (tensorRead (m := m) (n := n) P X)
    rw [tensor_read_sum P sum X,hx.2,one_pow,Complex.one_re] at u
    apply le_of_le_of_eq _ u
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg (fun i _ => (tensor_read_trial P pp i.val).nonneg hx.1)
  have nn (i) : 0 ≤ x i := (tensor_read_trial P pp i).nonneg dom.1
  obtain ⟨bp,bd⟩ := power _ f (fun i => ⟨n,tensor_read_trial P pp i.val⟩)
    (fun i => i.property) norm
  constructor
  · intro i e
    exact le_antisymm (le_of_not_gt (fun p => (bp ⟨i,p⟩).ne' e)) (nn i)
  · let v := fun i => (x i / (b i ^ h)) ^ ((1:ℝ) / (1 - h))
    change ∑ i, v i ≤ 1
    rw [← Fintype.sum_subtype_add_sum_subtype pos v]
    have vanish : ∑ i : {i // ¬ pos i}, v i.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have e : x i.val = 0 := le_antisymm (le_of_not_gt i.property) (nn i.val)
      unfold v
      rw [e,zero_div,Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hi.2)).ne']
    rw [vanish,add_zero]
    exact bd


def basisTest {d : ℕ} (U : Space d) (i : Fin d) : Space d :=
  vecMulVec (fun j => U j i) (star (fun j => U j i))

theorem basis_sum {d : ℕ} (U : Space d) (hu : U * Uᴴ = 1) : ∑ i, basisTest U i = 1 := by
  rw [← hu]
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    basisTest,vecMulVec_apply,Pi.star_apply]

theorem basis_read {d : ℕ} (U X : Space d) (i : Fin d) :
    expectation X (basisTest U i) = ((Uᴴ * X * U) i i).re := by
  rw [expectation,basisTest,mul_vecMulVec,trace_vecMulVec,Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dotProduct,Pi.star_apply,Matrix.conjTranspose_apply,mulVec,Matrix.mul_apply]
  exact mul_comm _ _

theorem all_tensor_bases (pb : B.PosSemidef)
    (dom : M ∈ bareRegion (flatStates m ∪ {B}))
    (ht : 1 < M.trace.re) (off : M ∉ bareRegion {B}) :
    ∃ h ∈ Ioo (0:ℝ) 1, ∀ (n : ℕ) (U : Space (m^n)), U * Uᴴ = 1 →
      let x := fun i => ((Uᴴ * matTensorPow M n * U) i i).re
      let b := fun i => ((Uᴴ * matTensorPow B n * U) i i).re
      (∀ i, b i = 0 → x i = 0) ∧
        ∑ i, (x i / (b i ^ h)) ^ ((1:ℝ) / (1 - h)) ≤ 1 := by
  obtain ⟨h,e,p⟩ := all_tensor_measurements pb dom ht off
  refine ⟨h,e,?_⟩
  intro n U hu
  simpa only [tensorRead,basis_read] using
    p n _ (basisTest U) (fun _ => posSemidef_vecMulVec_self_star _) (basis_sum U hu)

end QuantumSpectral

#print axioms QuantumSpectral.tensorRead
#print axioms QuantumSpectral.tensor_read_trial
#print axioms QuantumSpectral.tensor_read_sum
#print axioms QuantumSpectral.all_tensor_measurements
#print axioms QuantumSpectral.basisTest
#print axioms QuantumSpectral.basis_sum
#print axioms QuantumSpectral.basis_read
#print axioms QuantumSpectral.all_tensor_bases
