import RowEmission

noncomputable section
namespace QuantumCommon.RowEmission
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I G ι : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Y : ι → Sq I} {σ : Sq I} {r g : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem power_scale (a : ℝ) (A : Sq I) (n : ℕ) :
    tensorPowerMat (a • A) n = a^n • tensorPowerMat A n := by
  ext x y : 1
  simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]

omit [Fintype I] [DecidableEq I] in
theorem power_one_sum (A B : Sq I) :
    tensorPowerMat (A+B) 1 = tensorPowerMat A 1 + tensorPowerMat B 1 := by
  ext i j : 1
  simp only [tensorPowerMat_apply,Fin.prod_univ_one,Matrix.add_apply]

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem expand_middle (A T S : Sq I) (V B : Sq G) :
    ((A - T - S) ⊗ₖ (V+B)) + (S ⊗ₖ V) + (T ⊗ₖ B) =
      (A ⊗ₖ (V+B)) - (T ⊗ₖ V) - (S ⊗ₖ B) := by
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.sub_apply,kroneckerMap_apply]
  ring

theorem scaled_reset (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : 0 ≤ r) (n k : ℕ) :
    RowEmission Y n (fun _ => tensorPowerMat (r • σ) k) := by
  refine ((prepare hy (tensorPowerMat_isQuantumState hs k) n).scale (pow_nonneg hr k)).congr ?_
  exact fun _ => (power_scale r σ k).symm

/-- All words containing both a retained and a reset site can be produced
from one fewer input copy. The outputs here are not normalized. -/
theorem mixed_terms (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : 0 ≤ r) (t : ℕ) :
    RowEmission Y t (fun i => tensorPowerMat (Y i + r • σ) (t+1) -
      tensorPowerMat (Y i) (t+1) - tensorPowerMat (r • σ) (t+1)) := by
  induction t with
  | zero =>
    refine ((scaled_reset hy hs hr 0 1).scale (le_refl (0:ℝ))).congr ?_
    intro i
    rw [power_one_sum,add_sub_cancel_left,sub_self,zero_smul]
  | succ t ih =>
    have m := (retain Y 1).add (scaled_reset hy hs hr 1 1)
    have f := ((ih.kron m).add ((scaled_reset hy hs hr t (t+1)).kron (retain Y 1))).add
      ((retain Y (t+1)).kron (scaled_reset hy hs hr 0 1))
    refine (f.rearrange (splitWord I (t+1) 1)).congr ?_
    intro i
    rw [expand_middle,tensor_split (Y i + r • σ) (t+1) 1,
      tensor_split (Y i) (t+1) 1,tensor_split (r • σ) (t+1) 1,power_one_sum]
    rfl

def Remainder (Y : ι → Sq I) (S : Sq I) (n : ℕ) (x : ℝ) : Prop :=
  RowEmission Y n (fun i => tensorPowerMat (Y i + S) (n+1) -
    (1-x) • tensorPowerMat (Y i) (n+1))

/-- Replace a fraction of the all-reset term by the given physical block.
This produces a small coefficient of the all-retained word in every row. -/
theorem remainder_start (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : 0 < r) (t : ℕ) (hg : g ∈ Set.Ioo (0:ℝ) 1)
    (step : Exact (fun i => tensorPowerMat (Y i) t)
      (fun i => g • tensorPowerMat (Y i) (t+1) + (1-g) • tensorPowerMat σ (t+1))) :
    ∃ u > (0:ℝ), ∀ c ∈ Set.Icc (0:ℝ) u, Remainder Y (r • σ) t c := by
  refine ⟨r^(t+1) * g,mul_pos (pow_pos hr _) hg.1,?_⟩
  intro c hc
  have cg := div_nonneg hc.1 hg.1.le
  have v : 0 ≤ r^(t+1) - c/g * (1-g) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right cg (sub_le_self _ hg.1.le)).trans
      ((div_le_iff₀ hg.1).mpr hc.2))
  have f := ((mixed_terms hy hs hr.le t).add ((of_exact step).scale cg)).add
    ((prepare hy (tensorPowerMat_isQuantumState hs (t+1)) t).scale v)
  refine f.congr ?_
  intro i
  rw [power_scale,smul_add,smul_smul,div_mul_cancel₀ _ hg.1.ne',smul_smul,
    sub_smul,sub_smul,one_smul]
  abel

end QuantumCommon.RowEmission
