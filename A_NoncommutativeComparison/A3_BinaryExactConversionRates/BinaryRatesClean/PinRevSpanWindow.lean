import PinRevSpanVector

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

def far (n : ℕ) (t : ℝ) (i : D) (a : (Fin n → D) × (Fin n → D)) :=
  3*t < |(((wordType a.1 i : ℤ) - wordType a.2 i : ℤ) : ℝ)|

instance far_dec (n : ℕ) (t : ℝ) (i : D) : DecidablePred (far n t i) :=
  fun _ => inferInstanceAs (Decidable (_ < (_:ℝ)))

def farProj (n : ℕ) (t : ℝ) (i : D) : Sq ((Fin n → D) × (Fin n → D)) :=
  Matrix.diagonal (fun a => if far n t i a then (1:ℂ) else 0)

theorem far_bound (h : 0 ≤ t) (u v : (Fin n → D) → ℂ)
    (a : LocalTail n B t ε u) (b : LocalTail n B t ε v) (i : D) (g : Rot D) :
    (pairRep n g * farProj n t i * (pairRep n g)ᴴ * vecMulVec (paired u v) (star (paired u v))).trace.re ≤
      ε * (star v ⬝ᵥ v).re + (star u ⬝ᵥ u).re * ε := by
  let W := wordRep n g⁻¹
  let p := fun x : Fin n → D => t < |(wordType x i:ℝ) -
    n * (((g⁻¹).val * B * (g⁻¹).valᴴ) i i).re|
  let _ : DecidablePred p := fun x => inferInstanceAs (Decidable (_ < (_:ℝ)))
  have test (x) (hx : far n t i x) : p x.1 ∨ p x.2 := by
    simp only [far,Int.cast_sub,Int.cast_natCast] at hx
    unfold p
    by_contra! q
    have l := abs_le.mp q.1
    have r := abs_le.mp q.2
    exact hx.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  have e : (pairRep n g⁻¹)ᴴ = pairRep n g := by rw [pair_inv,conjTranspose_conjTranspose]
  have eq : pairRep n g⁻¹ *ᵥ paired u v = paired (W *ᵥ u) (W *ᵥ v) := paired_action W u v
  rw [← pair_inv,← e,pure_action,eq,farProj,masked]
  apply (pair_tail_sum p (far n t i) test (W *ᵥ u) (W *ᵥ v)).trans
  have wi : Wᴴ * W = 1 := word_iso _ _
  rw [rotate_norm wi,rotate_norm wi]
  exact add_le_add (mul_le_mul_of_nonneg_right (a _ _) (by rw [length_square]; positivity))
    (mul_le_mul_of_nonneg_left (b _ _) (by rw [length_square]; positivity))

theorem centered_window (n : ℕ) (B : Sq D) (t : ℝ) (ht : 0 ≤ t) :
    ∃ V, Window n t (D := D) V ∧ ∀ (ε : ℝ) (u v : (Fin n → D) → ℂ),
      LocalTail n B t ε u → LocalTail n B t ε v →
      (star (paired u v) ⬝ᵥ (1-V) *ᵥ paired u v).re ≤
        Fintype.card D * (((n+1)^(2 * Fintype.card D ^ 2) : ℕ) : ℝ) *
          (ε * (star v ⬝ᵥ v).re + (star u ⬝ᵥ u).re * ε) := by
  have r : Representation (pairRep (D:=D) n) := ⟨pair_one n,pair_mul n,pair_inv n⟩
  have ph (i : D) : (farProj n t i).IsHermitian := by
    rw [Matrix.IsHermitian,farProj,diagonal_conjTranspose]
    congr 1
    funext a
    split <;> simp_all
  have pi (i : D) : farProj n t i * farProj n t i = farProj n t i := by
    rw [farProj,diagonal_mul_diagonal]
    congr 1
    funext a
    split <;> simp_all
  have sp (i : D) : farProj n t i ∈ Submodule.span ℂ (Set.range (pairRep (D:=D) n)) :=
    pair_filter n i (fun k => 3*t < |(k:ℝ)|)
  obtain ⟨V,c,e,h⟩ := center_cover r (pair_dim (n:=n)) (farProj n t) ph pi sp
  refine ⟨V,⟨c,?_⟩,?_⟩
  · intro U i a b l
    have z : farProj n t i * (pairRep n U * V) = 0 := by
      rw [← c.inv,← Matrix.mul_assoc,e,Matrix.zero_mul]
    have q : far n t i a := by simpa only [far,Int.cast_sub,Int.cast_natCast] using l
    have k := congrArg (fun X => X a b) z
    simpa only [farProj,diagonal_mul,ite_eq_left q,one_mul,Matrix.zero_apply] using k
  intro ε u v a b
  have z := h _ _ (Matrix.posSemidef_vecMulVec_self_star _) (far_bound ht u v a b)
  rwa [pure_trace] at z

end PinRev
#print axioms PinRev.far
#print axioms PinRev.farProj
#print axioms PinRev.far_bound
#print axioms PinRev.centered_window
#print axioms PinRev.far_dec