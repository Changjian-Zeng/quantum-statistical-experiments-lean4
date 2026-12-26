import QuantumCommon.AtReturnAngle
import QuantumCommon.AtReturnTensor

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2300000

variable {I J D : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    {Y : Fin 2 → Sq I} {W : Fin 2 → J → Sq I} {r σ : J → ℝ} {l : Fin 2 → J → ℝ}

/-- Each selected word is assembled at its literal positions. Repetition of
    symbols, shared words and the empty word are all allowed. -/
theorem AtReturnData.words (h : AtReturnData Y W r σ l) (f : D → Fin k → J) :
    AtReturnData (fcBlock Y k)
      (fun i g => jdInitialWord (fun j => W i (f g j)))
      (fun g => ∏ j, r (f g j)) (fun g => ∏ j, σ (f g j))
      (fun i g => ∏ j, l i (f g j)) := by
  refine ⟨fcBlock_state h.hy k, fun g => Finset.prod_pos (fun j _ => h.hr (f g j)),
    fun g => ⟨Finset.prod_nonneg (fun j _ => (h.hs (f g j)).1),
      Finset.prod_le_one₀ (fun j _ => (h.hs (f g j)).1) (fun j _ => (h.hs (f g j)).2)⟩,
    fun i g => Finset.prod_nonneg (fun j _ => h.hl i (f g j)),?_,?_,?_⟩
  · intro i g
    simp only [jdInitial_word_star,jdInitial_word_mul,atReturn_trace,h.hw,Complex.ofReal_prod]
  · intro g
    simp only [jdInitial_word_star,jdInitial_word_mul,atReturn_trace,h.ht,Complex.ofReal_prod,
      Finset.prod_mul_distrib]
  · intro i g
    rw [jdInitial_word_star,jdInitial_word_mul,atReturn_scale]
    refine atReturn_mono _ (fun _ => Y i) ?_ (fun j => h.hz i (f g j))
    intro j
    exact ((posSemidef_self_mul_conjTranspose (W i (f g j))).smul
      (show (0:ℂ) ≤ (l i (f g j):ℂ) by exact_mod_cast h.hl i (f g j))).nonneg

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty I]

/-- A single postprocessing channel and the matching tag allowances. -/
theorem atReturn_words (h : AtReturnData Y W r σ l) (f : D → Fin k → J) :
    let t := fun g => ∏ j, σ (f g j)
    let q := fun i g => (∏ j, r (f g j) * l i (f g j)) / Fintype.card D
    (∀ g, t g ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i g, 0 ≤ q i g) ∧
      (∀ i, ∑ g, q i g ≤ 1) ∧ Exact (atTagged t q) (fcBlock Y k) := by
  intro t q
  have h' := h.words f
  refine ⟨h'.hs,?_⟩
  simpa only [t,q,Finset.prod_mul_distrib] using h'.tagged

end QuantumCommon
