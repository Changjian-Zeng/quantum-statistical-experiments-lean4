import QuantumCommon.SpanLength

namespace QuantumCommon
open Matrix BlockDiagMemory

variable {ι ο τ : Type} [Fintype ι] [Fintype ο]

theorem rowSpan_preserves_cross [DecidableEq ι]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (h : (1 : Matrix ι ι ℂ) ∈ RowSpan X Y) (S T : Set τ)
    (hc : Crosses X S T) : Crosses Y S T := by
  obtain ⟨v,w,hv,hw,hne⟩ := hc
  by_contra hn
  have zeroPair (A : Matrix ι ι ℂ) (ha : A ∈ RowSpan X Y) :
      star v ⬝ᵥ (A *ᵥ w) = 0 := by
    unfold RowSpan at ha
    induction ha using Submodule.span_induction with
    | mem A hm =>
      obtain ⟨K,D,hk,hd,rfl⟩ := hm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      exact Classical.byContradiction (fun he =>
        hn ⟨_,_,fun i hi => hk i _ (hv i hi),fun i hi => hd i _ (hw i hi),he⟩)
    | zero => simp
    | add _ _ _ _ ha hb => rw [Matrix.add_mulVec,dotProduct_add,ha,hb,add_zero]
    | smul _ _ _ ha => rw [Matrix.smul_mulVec,dotProduct_smul,ha,smul_zero]
  exact hne (by simpa only [Matrix.one_mulVec] using zeroPair 1 h)

theorem crosses_word (X : τ → Matrix ι ι ℂ) (S T : Set τ) (hc : Crosses X S T) (n : ℕ) :
    Crosses (fun i => tensorPowerMat (X i) n) S T := by
  obtain ⟨v,w,hv,hw,hne⟩ := hc
  refine ⟨wordVec v n, wordVec w n,fun i hi => wordVec_mem (hv i hi) n,
    fun i hi => wordVec_mem (hw i hi) n,?_⟩
  rw [wordVec_dot]
  exact pow_ne_zero _ hne

/-- The finite family of intersection tests is equivalent to membership at some
positive input length in the mixed span. -/
theorem rowSpan_exists_iff [Fintype τ] [DecidableEq ι]
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    (∃ b : ℕ, 0 < b ∧ (1 : Matrix (Fin b → ι) (Fin b → ι) ℂ) ∈
      RowSpan (fun i => tensorPowerMat (X i) b) Y) ↔
    (∀ S T, Crosses X S T → Crosses Y S T) := by
  constructor
  · rintro ⟨b,_,h⟩ S T hc
    exact rowSpan_preserves_cross h S T (crosses_word X S T hc b)
  · exact support_rowSpan X Y

/-- A single prescribed tensor length detects all the intersection tests.
This criterion concerns support compatibility, before density calibration. -/
theorem rowSpan_fixed_iff [Fintype τ] [DecidableEq ι] [Nonempty ι]
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hx : ∀ i, X i ≠ 0)
    (hh : 2 ≤ Fintype.card τ) :
    ((1 : Matrix (Fin (2 * Fintype.card τ - 2) → ι) (Fin (2 * Fintype.card τ - 2) → ι) ℂ) ∈
      RowSpan (fun i => tensorPowerMat (X i) (2 * Fintype.card τ - 2)) Y) ↔
    (∀ S T, Crosses X S T → Crosses Y S T) :=
  ⟨fun h S T hc => rowSpan_preserves_cross h S T (crosses_word X S T hc _),
   fun hc => support_rowSpan_twice X Y hx hc hh⟩

end QuantumCommon

