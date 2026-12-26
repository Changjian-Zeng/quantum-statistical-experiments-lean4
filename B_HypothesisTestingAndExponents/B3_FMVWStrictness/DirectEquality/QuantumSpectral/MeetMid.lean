import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import QuantumSpectral.MeetPairData
import QuantumSpectral.GroupsWords

noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem shortU_lt_shortV {h : ℝ} (ha : 0 < h) (hb : h < 1) :
    shortU h < shortV h := by
  have c := (Real.strictConcaveOn_rpow ha hb).2
    (show (33/20 : ℝ) ∈ Ici 0 by norm_num) (show (33/5 : ℝ) ∈ Ici 0 by norm_num)
    (by norm_num) (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*(33/20) + (1/2:ℝ)*(33/5) = 33/8 by norm_num] at c
  have r (x : ℝ) (hx : 0 ≤ x) : x^(-h) = x⁻¹ ^ h := by
    rw [Real.inv_rpow hx, Real.rpow_neg hx]
  unfold shortU shortV
  rw [r _ (by norm_num), r _ (by norm_num), r _ (by norm_num)]
  norm_num only [inv_div]
  linarith

variable {d : ℕ} {x y : Fin d → ℝ}

theorem spectralProduct_mid {n : ℕ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (k : Fin d → Fin (n+1)) :
    spectralProduct (fun i => Real.sqrt (x i * y i)) k * 2 ≤
      spectralProduct x k + spectralProduct y k := by
  set z := spectralProduct (fun i => Real.sqrt (x i * y i)) k
  have sq : z ^ 2 = spectralProduct x k * spectralProduct y k := by
    unfold z spectralProduct
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (mul_nonneg (hx i) (hy i)), mul_pow]
  have a := spectralProduct_nonneg hx k
  have b := spectralProduct_nonneg hy k
  by_contra! ht
  have q := sq_lt_sq' (show -(z * 2) < spectralProduct x k + spectralProduct y k by linarith) ht
  nlinarith [sq_nonneg (spectralProduct x k - spectralProduct y k)]

/-- For every family, simultaneous nonnegative diagonals are closed under
the coordinate geometric midpoint. No invertibility of the endpoints is needed. -/
theorem bare_diag_mid {E : Set (Space d)} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (a : diagonal (fun i => (x i : ℂ)) ∈ bareRegion E)
    (b : diagonal (fun i => (y i : ℂ)) ∈ bareRegion E) :
    diagonal (fun i => (Real.sqrt (x i * y i) : ℂ)) ∈ bareRegion E := by
  let X : Space d := diagonal (fun i => (x i : ℂ))
  let Y : Space d := diagonal (fun i => (y i : ℂ))
  let Z : Space d := diagonal (fun i => (Real.sqrt (x i * y i) : ℂ))
  have pz : Z.PosSemidef :=
    PosSemidef.diagonal (fun i => Complex.real_le_real.mpr (Real.sqrt_nonneg _))
  refine ⟨pz, ?_⟩
  intro n f ht
  obtain ⟨i,hi⟩ := a.2 n f ht
  obtain ⟨j,hj⟩ := b.2 n f ht
  have pc : (matTensorPow X n + matTensorPow Y n -
      (matTensorPow Z n + matTensorPow Z n)).PosSemidef := by
    unfold X Y Z
    rw [tensor_diag_tag, tensor_diag_tag, tensor_diag_tag, diagonal_add,
        diagonal_add, diagonal_sub]
    apply PosSemidef.diagonal
    intro k
    simp only [Pi.zero_apply, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    apply Complex.real_le_real.mpr
    have g := spectralProduct_mid hx hy (spectralTag d n k)
    linarith
  have av : f Z + f Z ≤ f X + f Y := by
    obtain ⟨T,pt,eq⟩ := ht
    rw [eq X a.1, eq Y b.1, eq Z pz]
    have w := expectation_positive pc pt
    simp only [expectation, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add,
      Complex.sub_re, Complex.add_re, sub_nonneg] at w
    exact w
  change f X ≤ _ at hi
  change f Y ≤ _ at hj
  change ∃ w : ↥E, f Z ≤ f w.val
  rcases le_total (f X) (f Y) with l | l
  · exact ⟨j,le_trans (by linarith) hj⟩
  · exact ⟨i,le_trans (by linarith) hi⟩

theorem shortDiag_mid {E : Set (Space 4)} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : shortDiag x y ∈ bareRegion E) (b : shortDiag y x ∈ bareRegion E) :
    Real.sqrt (x*y) • shortJ ∈ bareRegion E := by
  let u : Fin 4 → ℝ := ![x,y,0,0]
  let v : Fin 4 → ℝ := ![y,x,0,0]
  have hu : ∀ i, 0 ≤ u i := by intro i; fin_cases i <;> simp [u,hx,hy]
  have hv : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> simp [v,hx,hy]
  have ea : diagonal (fun i => (u i : ℂ)) = shortDiag x y := by
    unfold shortDiag
    congr 1
    funext i
    fin_cases i <;> simp [u]
  have eb : diagonal (fun i => (v i : ℂ)) = shortDiag y x := by
    unfold shortDiag
    congr 1
    funext i
    fin_cases i <;> simp [v]
  have ez : diagonal (fun i => (Real.sqrt (u i * v i) : ℂ)) =
      Real.sqrt (x*y) • shortJ := by
    rw [shortJ_diag,shortDiag_smul]
    unfold shortDiag
    congr 1
    funext i
    fin_cases i <;> simp [u,v,mul_comm]
  rw [← ez]
  exact bare_diag_mid hu hv (ea.symm ▸ a) (eb.symm ▸ b)

end QuantumSpectral

#print axioms QuantumSpectral.shortU_lt_shortV
#print axioms QuantumSpectral.spectralProduct_mid
#print axioms QuantumSpectral.bare_diag_mid
#print axioms QuantumSpectral.shortDiag_mid
