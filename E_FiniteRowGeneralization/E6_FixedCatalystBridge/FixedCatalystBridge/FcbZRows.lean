import FcbPGram

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure

def phaseWord (ζ : ℂ) : Fin 3 → Fin 3 → ℂ :=
  ![![1, 1, 0], ![1, 0, 1], ![0, 1, ζ]]

def phaseRows (s ζ : ℂ) (i : Fin 3) : Fin 3 → ℂ :=
  s • phaseWord ζ i

def phaseExperiment (s ζ : ℂ) (i : Fin 3) : Sq (Fin 3) :=
  vecProj (phaseRows s ζ i)

theorem phase_scale : (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = 1/2 := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  norm_num

theorem phaseRows_gram (ζ : ℂ) (i j : Fin 3) :
    star (phaseRows (Real.sqrt (1/2) : ℂ) ζ i) ⬝ᵥ phaseRows (Real.sqrt (1/2) : ℂ) ζ j =
      (star (phaseWord ζ i) ⬝ᵥ phaseWord ζ j) / 2 := by
  unfold phaseRows
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,← mul_assoc,phase_scale]
  ring

theorem phaseRows_unit (ζ : ℂ) (h : ‖ζ‖ = 1) (i : Fin 3) :
    star (phaseRows (Real.sqrt (1/2) : ℂ) ζ i) ⬝ᵥ phaseRows (Real.sqrt (1/2) : ℂ) ζ i = 1 := by
  have hs : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  rw [phaseRows_gram]
  fin_cases i <;> norm_num [phaseWord,dotProduct,Fin.sum_univ_three,hs]

theorem phaseRows_01 (ζ : ℂ) :
    star (phaseRows (Real.sqrt (1/2) : ℂ) ζ 0) ⬝ᵥ phaseRows (Real.sqrt (1/2) : ℂ) ζ 1 = 1/2 := by
  rw [phaseRows_gram]
  simp [phaseWord,dotProduct,Fin.sum_univ_three]

theorem phaseRows_02 (ζ : ℂ) :
    star (phaseRows (Real.sqrt (1/2) : ℂ) ζ 0) ⬝ᵥ phaseRows (Real.sqrt (1/2) : ℂ) ζ 2 = 1/2 := by
  rw [phaseRows_gram]
  simp [phaseWord,dotProduct,Fin.sum_univ_three]

theorem phaseRows_12 (ζ : ℂ) :
    star (phaseRows (Real.sqrt (1/2) : ℂ) ζ 1) ⬝ᵥ phaseRows (Real.sqrt (1/2) : ℂ) ζ 2 = ζ/2 := by
  rw [phaseRows_gram]
  simp [phaseWord,dotProduct,Fin.sum_univ_three]

theorem phaseWord_rat (ζ : ℂ) (hr : ∃ a b : ℚ, ζ.re = a ∧ ζ.im = b) (i j : Fin 3) :
    ∃ a b : ℚ, (phaseWord ζ i j).re = a ∧ (phaseWord ζ i j).im = b := by
  have h0 : ∃ a b : ℚ, (0 : ℂ).re = a ∧ (0 : ℂ).im = b := ⟨0,0,by simp⟩
  have h1 : ∃ a b : ℚ, (1 : ℂ).re = a ∧ (1 : ℂ).im = b := ⟨1,0,by simp⟩
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact hr

theorem phaseExperiment_apply (ζ : ℂ) (i j k : Fin 3) :
    phaseExperiment (Real.sqrt (1/2) : ℂ) ζ i j k = phaseWord ζ i j * star (phaseWord ζ i k) / 2 := by
  rw [phaseExperiment,vecProj_apply,phaseRows,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,star_mul',Complex.star_def,Complex.conj_ofReal]
  linear_combination phaseWord ζ i j * starRingEnd ℂ (phaseWord ζ i k) * phase_scale

theorem phaseRows_rat (ζ : ℂ) (hr : ∃ a b : ℚ, ζ.re = a ∧ ζ.im = b)
    (i j k : Fin 3) :
    ∃ a b : ℚ, (phaseExperiment (Real.sqrt (1/2) : ℂ) ζ i j k).re = a ∧ (phaseExperiment (Real.sqrt (1/2) : ℂ) ζ i j k).im = b := by
  obtain ⟨a,b,ha,hb⟩ := phaseWord_rat ζ hr i j
  obtain ⟨c,d,hc,hd⟩ := phaseWord_rat ζ hr i k
  rw [phaseExperiment_apply,Complex.star_def]
  refine ⟨(a*c + b*d)/2,(b*c - a*d)/2,?_⟩
  simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,ha,hb,hc,hd]
  push_cast
  constructor <;> ring

end FixedCatalystBridge
