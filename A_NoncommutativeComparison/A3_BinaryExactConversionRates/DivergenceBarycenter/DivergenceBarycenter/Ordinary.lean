import DivergenceBarycenter.Identification

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {X : Type*} {S : System X} {P : Set (X → ℝ)} {D Q : X → ℝ}
  {s : spectrum S P → EReal} {F : ℝ → X → X → X} {c : ℝ}

theorem log_flag (pos : 0 < D S.ref) (hc : c ≠ 0) (q : ∀ x, 0 < Q x)
    (eq : ∀ x, D x = c * Real.log (Q x))
    (sum : ∀ x p, p ∈ middle → Q (F p x S.unit) = 1-p+p*Q x) :
    FlagLaw S F (normalize S D) (D S.ref / c : ℝ) := by
  constructor
  · intro x p hp
    have ne := div_ne_zero pos.ne' hc
    have e : D S.ref / c * normalize S D x = Real.log (Q x) := by
      unfold normalize
      rw [eq x]
      field_simp
    simp only [H,EReal.coe_ne_top,EReal.coe_ne_bot,EReal.coe_ne_zero.mpr ne,ite_false,
      EReal.toReal_coe,e,Real.exp_log (q x)]
    rw [normalize,eq (F _ _ _),sum _ _ hp,div_div_eq_mul_div,mul_comm c]
  · simp

theorem Tests.ordinary (a : Tests S P) (d : Divergence S D) (pos : 0 < D S.ref)
    (hs : Continuous s) (u : ∀ k : spectrum S P, FlagLaw S F k.val (s k))
    (hc : c ≠ 0) (q : ∀ x, 0 < Q x) (eq : ∀ x, D x = c * Real.log (Q x))
    (sum : ∀ x p, p ∈ middle → Q (F p x S.unit) = 1-p+p*Q x) :
    normalize S D ∈ spectrum S P :=
  (a.identify d pos hs u (log_flag pos hc q eq sum)).2.2
    (EReal.coe_ne_zero.mpr (div_ne_zero pos.ne' hc))

theorem Tests.converse (a : Tests S P) (h : Represented S P D) (pos : 0 ≤ D S.ref) :
    Divergence S D := by
  let _ := borel (spectrum S P)
  let _ : BorelSpace (spectrum S P) := ⟨rfl⟩
  let _ : CompactSpace (spectrum S P) := isCompact_iff_compactSpace.mp a.compact
  obtain ⟨μ,pr,_,m⟩ := h
  have i (x : X) : Integrable (fun k => k.val x) μ :=
    (coord x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · constructor
    · rw [m S.unit]
      simp [(a.laws _).1.unit]
    · intro x y
      rw [m (S.prod x y),m x,m y]
      simp only [show ∀ k : spectrum S P, k.val (S.prod x y) = k.val x + k.val y from
        fun k => (a.laws k).1.prod x y,integral_add (i x) (i y),mul_add]
    · intro x n
      rw [m (S.pow x n),m x]
      simp only [show ∀ k : spectrum S P, k.val (S.pow x n) = n * k.val x from
        fun k => (a.laws k).1.pow x n,integral_const_mul]
      ring
  · intro x y e
    rw [m y,m x]
    exact mul_le_mul_of_nonneg_left (integral_mono (i y) (i x)
      (fun k => (a.laws k).1.mono _ _ e)) pos

end DivergenceBarycenter
