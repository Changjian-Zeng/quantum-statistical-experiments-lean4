import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I]

theorem state_cap {α : Type} [Fintype α] {X : Sq I} {v : α → ℝ} {E : α → Sq I}
    (hX : IsQuantumState X) (sp : AtSpectrum X v E) (i : α) : v i ≤ 1 := by
  classical
  have h : AtAngle (E i) (E i) (E i) 1 :=
    ⟨sp.herm i, sp.idem i, sp.herm i, sp.idem i, sp.herm i, sp.idem i,
      sp.ne i, one_pos, by simp [sp.idem i]⟩
  have ht := (Complex.nonneg_iff.mp (Matrix.le_iff.mp (sp.weight_le i)).trace_nonneg).1
  simp only [trace_sub, trace_smul, smul_eq_mul, hX.2, Complex.sub_re,
    Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht
  exact (le_mul_of_one_le_right (sp.pos i).le h.trace_one_le).trans (sub_nonneg.mp ht)

variable [DecidableEq I]

theorem tensor_rect_floor {X : Sq I} (hx : IsQuantumState X)
    {m : ℝ} (hm : 0 < m)
    (hs : ∀ j, 0 < hx.1.1.eigenvalues j → m ≤ hx.1.1.eigenvalues j)
    {n : ℕ} {O : Type} [Fintype O] {C : Matrix (Fin n → I) O ℂ} {v : ℝ}
    (hc : C ≠ 0) (hv : 0 < v) (he : tensorPowerMat X n * C = (v:ℂ) • C) :
    m^n ≤ v := by
  have hn : C*Cᴴ ≠ 0 := by
    intro h
    exact hc (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [h,trace_zero]))
  have hstar : Cᴴ * tensorPowerMat X n = (v:ℂ) • Cᴴ := by
    simpa [conjTranspose_smul,tensorPowerMat_conjTranspose,hx.1.1.eq] using
      congrArg Matrix.conjTranspose he
  have eq : (C*Cᴴ) * tensorPowerMat X n = (v:ℂ) • (C*Cᴴ) := by
    rw [Matrix.mul_assoc, hstar, Matrix.mul_smul]
  exact atForward_word_lower hx.1 hn eq hv hm hs

theorem tensor_pair_floor {Z : Fin 2 → Sq I} (hz : ∀ i, IsQuantumState (Z i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Fin 2) (n : ℕ) (O : Type) [Fintype O]
      (C : Matrix (Fin n → I) O ℂ) (v : ℝ), C ≠ 0 → 0 < v →
        tensorPowerMat (Z i) n * C = (v:ℂ) • C → exp (-(↑n * L)) ≤ v := by
  choose j hp hu hm using fun i => atForward_minimum (hz i)
  let w := fun i => (hz i).1.1.eigenvalues (j i)
  let m := min (w 0) (w 1)
  have hm' : 0 < m := lt_min (hp 0) (hp 1)
  have hw (i : Fin 2) : m ≤ w i := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨-log m, neg_nonneg.mpr (log_nonpos hm'.le ((hw 0).trans (hu 0))), ?_⟩
  intro i n O _ C v hc hv he
  rw [mul_neg,neg_neg,exp_nat_mul,exp_log hm']
  exact tensor_rect_floor (hz i) hm' (fun k hk => (hw i).trans (hm i k hk)) hc hv he

end WordFixed
#print axioms WordFixed.state_cap
#print axioms WordFixed.tensor_rect_floor
#print axioms WordFixed.tensor_pair_floor
