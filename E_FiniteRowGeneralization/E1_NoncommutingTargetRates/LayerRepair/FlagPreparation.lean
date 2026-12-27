import OrbitConversion

/-! A binary flag independent of the noisy label conditional on the source row. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    {X : ι → Sq I}

section Labels
variable (P : ι → Prop) [DecidablePred P]

def flagWeight (i : ι) (x : Fin 2 × ι) : ℂ :=
  if P i then (if x.1 = 0 then (letterWeight i x.2 : ℂ) else 0)
  else ((1/2 : ℝ) : ℂ) * (letterWeight i x.2 : ℂ)

def flagRows (i : ι) : Sq (Fin 2 × ι) := diagonal (flagWeight P i)

private theorem flag_label_pos (i r : ι) : 0 < (letterWeight i r : ℂ) := by
  exact posDef_diagonal_iff.mp (noisy_letter_faithful i).1 r

theorem flag_state (i : ι) : IsQuantumState (flagRows P i) := by
  constructor
  · apply posSemidef_diagonal_iff.mpr
    rintro ⟨f,r⟩
    have l := (flag_label_pos i r).le
    unfold flagWeight
    split
    · split
      · exact l
      · exact le_rfl
    · exact mul_nonneg (by exact_mod_cast (by norm_num : (0:ℝ) ≤ 1/2)) l
  · have s : ∑ r, (letterWeight i r : ℂ) = 1 := by
      simpa only [noisyLetter,trace_diagonal] using (noisy_letter_faithful i).2
    rw [flagRows,trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two]
    by_cases h : P i <;> simp [flagWeight,h,← Finset.mul_sum,s]
    norm_num

theorem flag_range (i : ι) (v : Fin 2 × ι → ℂ) :
    v ∈ LinearMap.range (flagRows P i).mulVecLin ↔
      ∀ x, P i → x.1 ≠ 0 → v x = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ x hi hx
    simp [flagRows,mulVec_diagonal,flagWeight,hi,hx]
  intro h
  refine ⟨fun x => v x / flagWeight P i x,?_⟩
  funext x
  rw [flagRows,mulVecLin_apply,mulVec_diagonal]
  by_cases hi : P i
  · by_cases hx : x.1 = 0
    · apply mul_div_cancel₀
      simpa [flagWeight,hi,hx] using (flag_label_pos i x.2).ne'
    · simp [h x hi hx]
  · apply mul_div_cancel₀
    rw [flagWeight,ite_eq_right hi]
    exact mul_ne_zero (by norm_num) (flag_label_pos i x.2).ne'

/-- The same label distribution can be decoded by a different channel on each flag. -/
theorem flag_read {D : Type} [Fintype D] [DecidableEq D] (A B : ι → Sq D)
    (ha : Exact noisyLetter A) (hb : Exact noisyLetter B) :
    Exact (flagRows P) (fun i => if P i then A i
      else (1/2 : ℝ) • A i + (1/2 : ℝ) • B i) := by
  obtain ⟨R,hr,er⟩ := (diagonal_exact_iff _ _).mp ha
  obtain ⟨S,hs,es⟩ := (diagonal_exact_iff _ _).mp hb
  apply (diagonal_exact_iff _ _).mpr
  refine ⟨fun x => if x.1 = 0 then R x.2 else S x.2,?_,?_⟩
  · intro x
    dsimp only
    split
    · exact hr _
    · exact hs _
  intro i
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Complex.coe_smul] at er es
  by_cases h : P i
  · simp [flagWeight,h,er]
  · simp only [flagWeight,h,ite_false,ite_true,one_ne_zero,mul_smul,
      ← Finset.smul_sum,er,es,Complex.coe_smul]
end Labels

open scoped Classical

/-- The anchor determines the rows on which the second flag is impossible. -/
theorem flag_prepared (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) (j : ι) :
    Prepared X (flagRows fun i =>
      LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin) := by
  let P := fun i => LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin
  apply (prepared_iff_tests hx (flag_state P)).mpr
  refine ⟨fun _ _ e => congrArg _ (hi e),?_,?_⟩
  · intro i k hik v hv
    exact (flag_range P k v).mpr fun x hk => (flag_range P i v).mp hv x (hik.trans hk)
  let v : Fin 2 × ι → ℂ := Pi.single (0,j) 1
  have hv : v ≠ 0 := by
    intro e
    simpa [v] using congrFun e (0,j)
  apply common_covers hv
  intro i
  apply (flag_range P i v).mpr
  intro x _ hx
  have e : x ≠ (0,j) := fun he => hx (congrArg Prod.fst he)
  simp [v,e]

/-- A single positive input length works for all output spaces and both decoders. -/
theorem flag_preparation (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) (j : ι) :
    ∃ t : ℕ, 0 < t ∧ ∀ {D : Type} [Fintype D] [DecidableEq D] (A B : ι → Sq D),
      Exact noisyLetter A → Exact noisyLetter B →
      Exact (fun i => tensorPowerMat (X i) t)
        (fun i => if LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin
          then A i else (1/2 : ℝ) • A i + (1/2 : ℝ) • B i) := by
  obtain ⟨t,ht,p⟩ := flag_prepared hx hi j
  exact ⟨t,ht,fun A B ha hb => exact_trans p (flag_read _ A B ha hb)⟩

end QuantumCommon
