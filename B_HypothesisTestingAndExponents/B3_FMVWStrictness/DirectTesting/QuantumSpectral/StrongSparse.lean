import QuantumSpectral.StrongEquator
import QuantumSpectral.StrongClosure

namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem phase_square (z : Circle) : phaseFamily z * phaseFamily z =
    (phaseFamily z).trace • phaseFamily z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply,
    phaseFamily, phaseState, vecMulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem equator_square (z : Circle) :
    equatorPoint z * equatorPoint z = equatorPoint z := by
  have eq : phaseFamily z * phaseFamily z = (2:ℝ) • phaseFamily z := by
    rw [phase_square,phase_trace]
    ext i j
    simp [Complex.real_smul]
  rw [equatorPoint,Matrix.smul_mul,Matrix.mul_smul,eq,smul_smul _ (2:ℝ),inv_mul_cancel₀
    (by norm_num : (2:ℝ) ≠ 0),one_smul]

/-- The complementary rank-one effect rejects its equatorial state exactly. -/
theorem equator_complement {Y : Space 2} (hy : Y ∈ equator) :
    Readout 2 1 (fun Z => expectation Z (1-Y)) ∧
    expectation (phaseState 0) (1-Y) = (2:ℝ)⁻¹ ∧ expectation Y (1-Y) = 0 := by
  have e := equator_family.2 Y hy
  have pos := (state_effect e.1 e.2).2
  have tr : (1-Y).trace = 1 := by
    rw [trace_sub, e.2, trace_one]
    norm_num
  refine ⟨⟨_,state_effect (tensor_positive pos 1) (by rw [matTensorPow_trace,tr,one_pow]),
    fun Z _ => ?_⟩,?_,?_⟩
  · change expectation Z (1-Y) = _
    rw [expectation,expectation,← word_mul,matTensorPow_trace,pow_one]
  · obtain ⟨z,rfl⟩ := hy
    rw [expectation,Matrix.mul_sub,Matrix.mul_one,trace_sub,phase_center_trace,
      equatorPoint, Matrix.mul_smul,trace_smul, Complex.real_smul]
    have h : (phaseState 0 * phaseFamily z).trace = 1 := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
        phaseFamily,phaseState,vecMulVec_apply,Pi.star_apply]
      simp
    rw [h]
    norm_num
  · obtain ⟨z,rfl⟩ := hy
    rw [expectation, Matrix.mul_sub, Matrix.mul_one, equator_square, sub_self,
      trace_zero, Complex.zero_re]

theorem equator_product {k : ℕ} (p : Fin k → Space 2) (hp : ∀ i, p i ∈ equator) :
    ∃ f, Readout 2 k f ∧ f (phaseState 0) = ((2:ℝ)⁻¹)^k ∧ ∀ i, f (p i) = 0 := by
  induction k with
  | zero => exact ⟨_,readout_one 2 0,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,hf,ok,zero⟩ := ih (fun i => p i.succ) (fun i => hp i.succ)
    obtain ⟨hg,half,kill⟩ := equator_complement (hp 0)
    refine ⟨_,hf.mul hg,?_,?_⟩
    · rw [ok,half,pow_succ]
    · intro i
      cases i using Fin.cases with
      | zero => rw [kill,mul_zero]
      | succ j => rw [zero j,zero_mul]

theorem equator_sparse {F : Set (Space 2)} {n : ℕ} (sub : F ⊆ equator) (fin : F.Finite)
    (hn : F.ncard ≤ n) (r : ℝ) :
    StrongFeasible {phaseState 0} F n r (Real.exp (-(F.ncard:ℝ)*Real.log 2)) := by
  let _ := fin.fintype
  let e : Fin F.ncard ≃ ↥F := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥F = F.ncard from Nat.card_eq_fintype_card.symm)).symm
  obtain ⟨f,hf,one,kill⟩ :=
    equator_product (fun i => (e i).val) (fun i => sub (e i).property)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨_,hf.mul (readout_one 2 l),?_,?_⟩
  · rintro _ rfl
    rw [one,phase_center_trace,Complex.one_re,one_pow,mul_one,neg_mul,Real.exp_neg,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),inv_pow]
  · intro Z hZ
    obtain ⟨i,hi⟩ := e.surjective ⟨Z,hZ⟩
    have he := kill i
    rw [hi] at he
    change f Z = 0 at he
    rw [he,zero_mul]
    exact (Real.exp_pos _).le

end QuantumSpectral
