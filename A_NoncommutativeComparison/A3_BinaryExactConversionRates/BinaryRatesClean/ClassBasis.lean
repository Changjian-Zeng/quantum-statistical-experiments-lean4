import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory

variable {I O : Type} [Fintype I] [DecidableEq O]

def fiberSize (c : I × I → O) (j : O) : ℕ :=
  (Finset.univ.filter (fun p => c p = j)).card

def fiberBasis (c : I × I → O) (j : O) : Sq I :=
  Matrix.of fun a b => if c (a,b) = j then (Real.sqrt (fiberSize c j) : ℂ)⁻¹ else 0

theorem fiberSize_pos (c : I × I → O) (p : I × I) : 0 < fiberSize c (c p) :=
  Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem fiber_orth (c : I × I → O) (hc : Function.Surjective c) (i j : O) :
    ((fiberBasis c i)ᴴ * fiberBasis c j).trace = (1 : Sq O) i j := by
  rw [Matrix.one_apply]
  have hs : ((fiberBasis c i)ᴴ * fiberBasis c j).trace =
      ∑ p : I × I, star (fiberBasis c i p.1 p.2) * fiberBasis c j p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hs]
  split_ifs with h
  · subst j
    have hp : 0 < fiberSize c i := by
      obtain ⟨p,rfl⟩ := hc i
      exact fiberSize_pos c p
    have he : (Real.sqrt (fiberSize c i) : ℂ)^2 = (fiberSize c i : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    trans ∑ p : I × I, if c p = i then (fiberSize c i : ℂ)⁻¹ else 0
    · apply Finset.sum_congr rfl
      intro p _
      by_cases e : c p = i
      · simp [fiberBasis, e, ← sq, inv_pow, he]
      · simp [fiberBasis, e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne' : (fiberSize c i : ℂ) ≠ 0)
  · apply Finset.sum_eq_zero
    intro p _
    by_cases hi : c p = i
    · simp [fiberBasis, hi, h]
    · simp [fiberBasis, hi]

theorem fiber_span [Fintype O] (c : I × I → O) (T : Sq I) :
    T ∈ Submodule.span ℂ (Set.range (fiberBasis c)) ↔
      ∀ a b u v, c (a,b) = c (u,v) → T a b = T u v := by
  constructor
  · intro ht a b u v he
    induction ht using Submodule.span_induction with
    | mem W hw =>
      obtain ⟨j,rfl⟩ := hw
      simp [fiberBasis, he]
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx,hy]
    | smul _ _ _ hx => simp [hx]
  · intro h
    classical
    let r (j : O) : ℂ := if hj : ∃ p, c p = j then T hj.choose.1 hj.choose.2 else 0
    have hr (a b : I) : r (c (a,b)) = T a b := by
      have e : ∃ p, c p = c (a,b) := ⟨(a,b), rfl⟩
      rw [show r (c (a,b)) = T e.choose.1 e.choose.2 from dite_eq_left e]
      exact h _ _ _ _ e.choose_spec
    have hw : T = ∑ j : O, (r j * (Real.sqrt (fiberSize c j) : ℂ)) • fiberBasis c j := by
      ext a b : 1
      have hp := fiberSize_pos c (a,b)
      have hn : (Real.sqrt (fiberSize c (c (a,b))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
      simp [Matrix.sum_apply, fiberBasis, mul_ite, hr, mul_assoc, hn]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))

end WordFixed

#print axioms WordFixed.fiberSize
#print axioms WordFixed.fiberBasis
#print axioms WordFixed.fiberSize_pos
#print axioms WordFixed.fiber_orth
#print axioms WordFixed.fiber_span
