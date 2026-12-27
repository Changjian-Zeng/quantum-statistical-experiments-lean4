import ChoiEquations

/-! Product permutations fixing every input and output row preserve the
Choi equations, both individually and after averaging. -/
namespace QuantumCommon
open Matrix QCert StateMixtures

private theorem choi_rows_permute {ι I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {X : ι → Sq I} {Y : ι → Sq J} {C : Sq (I × J)}
    (h : ChoiRows X Y C) (e : Equiv.Perm I) (f : Equiv.Perm J)
    (hx : ∀ i, (X i).submatrix e e = X i) (hy : ∀ i, (Y i).submatrix f f = Y i) :
    ChoiRows X Y (C.submatrix (Equiv.prodCongr e f) (Equiv.prodCongr e f)) := by
  constructor
  · intro a b
    change (∑ j, C (e a,f j) (e b,f j)) = _
    rw [Equiv.sum_comp f (fun j => C (e a,j) (e b,j)),h.1]
    simp only [e.injective.eq_iff]
  intro t i j
  have ex (a b : I) : X t (e a) (e b) = X t a b :=
    congrArg (fun A => A a b) (hx t)
  have ey : Y t (f i) (f j) = Y t i j := congrArg (fun A => A i j) (hy t)
  rw [← ey,← h.2 t (f i) (f j)]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  refine Fintype.sum_equiv e _ _ fun b => ?_
  rw [ex]
  rfl

theorem choi_rows_average {ι I J G : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Group G] [Fintype G]
    {X : ι → Sq I} {Y : ι → Sq J} {C : Sq (I × J)}
    (p : G →* Equiv.Perm (I × J)) (h : ChoiRows X Y C)
    (hp : ∀ g, ∃ e : Equiv.Perm I, ∃ f : Equiv.Perm J, p g = Equiv.prodCongr e f ∧
      (∀ i, (X i).submatrix e e = X i) ∧ (∀ i, (Y i).submatrix f f = Y i)) :
    ChoiRows X Y (average p C) := by
  have hg (g : G) : ChoiRows X Y (C.submatrix (p g) (p g)) := by
    obtain ⟨e,f,he,hx,hy⟩ := hp g
    rw [he]
    exact choi_rows_permute h e f hx hy
  have norm (z : ℂ) : (Fintype.card G : ℝ)⁻¹ • (∑ _g : G, z) = z := by
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (by positivity) _
  constructor
  · intro a b
    simp only [average,Matrix.smul_apply,Matrix.sum_apply,← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [fun g => (hg g).1 a b]
    exact norm _
  intro t i j
  simp only [average,Matrix.smul_apply,Matrix.sum_apply,mul_smul_comm,
    Finset.mul_sum,← Finset.smul_sum]
  simp_rw [show ∀ a, (∑ b, ∑ g, X t a b * C.submatrix (p g) (p g) (a,i) (b,j)) =
    ∑ g, ∑ b, X t a b * C.submatrix (p g) (p g) (a,i) (b,j) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [fun g => (hg g).2 t i j]
  exact norm _

end QuantumCommon
