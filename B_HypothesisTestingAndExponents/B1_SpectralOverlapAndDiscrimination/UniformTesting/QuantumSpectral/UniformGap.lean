import QuantumSpectral.SlicePSD
import QuantumSpectral.BodyTangent

/-! An orthogonal family versus the uniform state.
The family optimum is strictly larger than every individual optimum
at every positive length, even with a common eigenbasis. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {I : Type} [Fintype I] [Nonempty I]

private theorem projection_effect {P : Space m} (h : Proj P) : Eff P := by
  have a := posSemidef_conjTranspose_mul_self P
  have b := posSemidef_conjTranspose_mul_self (1 - P)
  rw [h.1,h.2] at a
  rw [conjTranspose_sub,conjTranspose_one,h.1,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,h.2,sub_self,sub_zero] at b
  exact ⟨a,b⟩

private theorem atoms_loss (X : I → Space m) (h : ∀ i, Proj (X i))
    (tr : ∀ i, (X i).trace = 1) (o : ∀ i j, i ≠ j → X i * X j = 0)
    {c : ℝ} (hn : 0 ≤ c) (hc : Fintype.card I * c ≤ 1) :
    loss (range X) ({(c:ℂ) • (1 : Space m)}) = Fintype.card I * c := by
  classical
  let P := ∑ i, X i
  have pi (i) : X i * P = X i := by
    unfold P
    rw [Matrix.mul_sum,Finset.sum_eq_single i]
    · exact (h i).2
    · exact fun j _ hji => o i j hji.symm
    · simp
  have hp : Proj P := by
    constructor
    · simp only [P,conjTranspose_sum,(h _).1]
    · exact (Matrix.sum_mul _ _ _).trans (Finset.sum_congr rfl fun i _ => pi i)
  have tp : P.trace = Fintype.card I := by simp [P,trace_sum,tr]
  have he := projection_effect hp
  have pt (T : Space m) : ((c:ℂ) • (1 : Space m) * T).trace.re = c * T.trace.re := by
    rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  have key : IsLeast {b | Allows (range X) ({(c:ℂ) • (1 : Space m)}) b}
      ((Fintype.card I : ℝ) * c) := by
    constructor
    · refine ⟨P,he,?_⟩
      rintro _ ⟨i,rfl⟩ _ rfl
      rw [risk,Matrix.mul_sub,Matrix.mul_one,pi,sub_self,trace_zero,Complex.zero_re,zero_add,
        pt,tp,Complex.natCast_re,mul_comm]
    · rintro b ⟨T,hT,hb⟩
      have all (i : I) (_ : i ∈ Finset.univ) :
          (X i * (1-T)).trace.re + c * T.trace.re ≤ b := by
        rw [← pt]
        exact hb _ (mem_range_self i) _ (mem_singleton _)
      have sum := Finset.sum_le_sum all
      rw [Finset.sum_add_distrib,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,
        Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at sum
      have lo := trace_pos hp hT.2
      have op : Proj (1-P) := by
        exact ⟨by rw [conjTranspose_sub,conjTranspose_one,hp.1],by
          rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp.2,sub_self,sub_zero]⟩
      have z := trace_pos op hT.1
      rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at z
      change (P * (1-T)).trace.re + _ ≤ _ at sum
      rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,tp,Complex.natCast_re] at lo sum
      have cp : 0 < (Fintype.card I : ℝ) := by positivity
      apply le_of_mul_le_mul_left _ cp
      linarith only [sum, mul_nonneg (sub_nonneg.mpr hc) lo, mul_nonneg (mul_nonneg cp.le hn) z]
  exact key.csInf_eq

private theorem atoms_tensor_loss (X : I → Space m) (h : ∀ i, Proj (X i))
    (tr : ∀ i, (X i).trace = 1) (o : ∀ i j, i ≠ j → X i * X j = 0)
    {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : 0 < n) (le : Fintype.card I * c^n ≤ 1) :
    blockLoss (range X) ({(c:ℂ) • (1 : Space m)}) 0 0 n = Fintype.card I * c^n := by
  let A := fun i => matTensorPow (X i) n
  have a (i) : Proj (A i) := by
    unfold A
    exact ⟨by rw [word_adj,(h i).1],by rw [← word_mul,(h i).2]⟩
  have t (i) : (A i).trace = 1 := by simp [A,matTensorPow_trace,tr]
  have q (i j) (ne : i ≠ j) : A i * A j = 0 := by
    unfold A
    rw [← word_mul,o i j ne]
    cases n with
    | zero => omega
    | succ n =>
      change matTensor (matTensorPow (0 : Space m) n) (0 : Space m) = 0
      ext x y
      simp [matTensor_apply]
  have e : matTensorPow ((c:ℂ) • (1 : Space m)) n =
      ((c^n:ℝ):ℂ) • (1 : Space (m^n)) := by
    have w := word_scale (1 : Space m) (Real.log c) n
    rwa [Real.exp_log hc,power_unit,scale,Real.exp_nat_mul,Real.exp_log hc] at w
  have l : blockRows (range X) 0 n = range A := by
    simp only [blockRows,scale,mul_zero,Real.exp_zero,
      Complex.ofReal_one,one_smul,A]
    exact (Set.range_comp (fun a => matTensorPow a n) X).symm
  have r : blockRows ({(c:ℂ) • (1 : Space m)}) 0 n =
      {((c^n:ℝ):ℂ) • (1 : Space (m^n))} := by
    simp only [blockRows,image_singleton,scale,mul_zero,Real.exp_zero,Complex.ofReal_one,one_smul,e]
  rw [blockLoss,l,r]
  exact atoms_loss A a t q (pow_nonneg hc.le _) le


/-- In dimension m > 1 both families are commuting trace-one states. For
every positive block length the minimax loss exceeds every individual loss
by a factor exactly m, even though the two root limits agree. -/
theorem uniform_gap (hm : 1 < m) :
    ∃ (S : Set (Space m)) (Y : Space m), S.Finite ∧ S.Nonempty ∧
      Y.PosSemidef ∧ Y.trace = 1 ∧
      (∀ X ∈ S, X.PosSemidef ∧ X.trace = 1 ∧ X * Y = Y * X) ∧
      (∀ X ∈ S, ∀ Z ∈ S, X * Z = Z * X) ∧
      ∀ n : ℕ, 0 < n →
        blockLoss S {Y} 0 0 n = m * ((m:ℝ)⁻¹)^n ∧
        ∀ X ∈ S, blockLoss {X} {Y} 0 0 n = ((m:ℝ)⁻¹)^n ∧
          blockLoss {X} {Y} 0 0 n < blockLoss S {Y} 0 0 n := by
  have : NeZero m := ⟨by omega⟩
  have pm : 1 < (m:ℝ) := by exact_mod_cast hm
  have pp : 0 < (m:ℝ) := zero_lt_one.trans pm
  let c := (m:ℝ)⁻¹
  have pc : 0 < c := inv_pos.mpr pp
  have uc : c ≤ 1 := inv_le_one_of_one_le₀ pm.le
  let X : Fin m → Space m := fun i => diagonal (Pi.single i 1)
  have hp (i) : Proj (X i) := by
    unfold X
    constructor
    · simp
    · rw [diagonal_mul_diagonal]
      congr 1
      funext a
      simp [Pi.single_apply]
  have ht (i) : (X i).trace = 1 := by simp [X,Matrix.trace,Pi.single_apply]
  have ho (i j) (ne : i ≠ j) : X i * X j = 0 := by
    unfold X
    rw [diagonal_mul_diagonal,← diagonal_zero]
    congr 1
    funext a
    by_cases e : a = i
    · simp [e,Pi.single_eq_of_ne ne]
    · simp [Pi.single_eq_of_ne e]
  let Y := (c:ℂ) • (1 : Space m)
  refine ⟨range X,Y,finite_range _,range_nonempty _,PosSemidef.one.smul
    (Complex.zero_le_real.mpr pc.le),?_,?_,?_,fun n hn => ?_⟩
  · have nz : (m:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    simp [Y,trace_smul,c,nz]
  · rintro _ ⟨i,rfl⟩
    exact ⟨(projection_effect (hp i)).1,ht i,by simp [Y]⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    by_cases ne : i = j
    · rw [ne]
    · rw [ho i j ne,ho j i (Ne.symm ne)]
  have low : c^n ≤ c := by simpa using pow_le_pow_of_le_one pc.le uc hn
  have le : (Fintype.card (Fin m):ℝ) * c^n ≤ 1 := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left low pp.le).trans_eq (mul_inv_cancel₀ pp.ne')
  have many := atoms_tensor_loss X hp ht ho pc n hn le
  rw [Fintype.card_fin] at many
  refine ⟨many,?_⟩
  rintro _ ⟨i,rfl⟩
  have one := atoms_tensor_loss (fun _ : Unit => X i) (fun _ => hp i) (fun _ => ht i)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) pc n hn (by simpa using low.trans uc)
  simp only [range_const,Fintype.card_unit,Nat.cast_one,one_mul] at one
  exact ⟨one,one.trans_lt ((lt_mul_of_one_lt_left (pow_pos pc n) pm).trans_eq many.symm)⟩

end QuantumSpectral

#print axioms QuantumSpectral.uniform_gap
