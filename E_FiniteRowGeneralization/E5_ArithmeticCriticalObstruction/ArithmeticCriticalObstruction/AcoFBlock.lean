import AcoFScore

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

omit [Fintype I] in
theorem f_diag_power (m : I → ℝ) (n : ℕ) :
    tensorPowerMat (FDiag m) n = FDiag (fun x : Fin n → I => ∏ i, m (x i)) := by
  ext x y
  rw [tensorPowerMat_apply]
  dsimp only
  rw [Matrix.diagonal_apply]
  split
  · next h => subst y; simp only [Matrix.diagonal_apply_eq,Complex.ofReal_prod]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem f_power {X : Bool → Sq I} (m : I → ℝ)
    (hx : X true = FDiag m * X false * FDiag m) (n : ℕ) :
    tensorPowerMat (X true) n =
      FDiag (fun x : Fin n → I => ∏ i, m (x i)) * tensorPowerMat (X false) n *
        FDiag (fun x : Fin n → I => ∏ i, m (x i)) := by
  rw [← f_diag_power,hx,tensorPowerMat_mul,tensorPowerMat_mul]

theorem f_block {X Y : Bool → Sq I} (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : X true = FDiag m * X false * FDiag m)
    (hy : Y true = FDiag m * Y false * FDiag m)
    (hp : (X false).PosDef) (he : ∀ i, X false i i = Y false i i)
    {n : ℕ} (h : plainBlocks X Y n n) (x y : Fin n → I)
    (hn : tensorPowerMat (Y false) n x y ≠ 0) :
    ∃ a b, tensorPowerMat (X false) n a b ≠ 0 ∧
      (∏ i, m (x i)) = ∏ i, m (a i) ∧ (∏ i, m (y i)) = ∏ i, m (b i) := by
  refine f_match (X := fun i => tensorPowerMat (X i) n)
    (Y := fun i => tensorPowerMat (Y i) n) (fun x => ∏ i, m (x i))
    (fun x => Finset.prod_pos fun i _ => hm _) (f_power m hx n) (f_power m hy n)
    (tensorPowerMat_posDef hp n) ?_ h x y hn
  intro w
  simp only [tensorPowerMat_apply,he]

theorem f_block_bound [Nonempty I] {X Y : Bool → Sq I} (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : X true = FDiag m * X false * FDiag m)
    (hy : Y true = FDiag m * Y false * FDiag m)
    (hp : (X false).PosDef) (he : ∀ i, X false i i = Y false i i)
    (ht : ∀ i, (X i).trace = 1) (hv : ∃ i, m i ≠ 1)
    {n k : ℕ} (h : plainBlocks X Y n k) : k ≤ n := by
  obtain ⟨r,hr,hr',hw⟩ := f_score m hm hx hp ht hv
  have hw' : (FDiag m * Y false).trace = (r:ℂ) := by
    rw [← hw]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,he]
  obtain ⟨Φ,hΦ⟩ := h
  dsimp only at hΦ
  have ha := hΦ true
  rw [f_power m hx n,f_power m hy k] at ha
  have hu := f_mono Φ _ _ _ _ (tensorPowerMat_posDef hp n).posSemidef
    (fun y => Finset.prod_pos fun i _ => hm _) (hΦ false) ha
  rw [← f_diag_power,← f_diag_power,tensorPowerMat_mul,tensorPowerMat_mul,
    tensorPowerMat_trace,tensorPowerMat_trace,hw,hw',← Complex.ofReal_pow,
    ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at hu
  by_contra! hh
  exact (pow_lt_pow_right_of_lt_one₀ hr hr' hh).not_ge hu

end ArithmeticCriticalObstruction
