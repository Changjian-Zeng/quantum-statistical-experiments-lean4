import TiltLabel
import TiltCover

noncomputable section
namespace AngleAssembly
open FlagSlopes Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] {R : K → Type} [∀ i, Fintype (R i)] {s : K → ℝ} {h : ∀ i, R i → ℝ}
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {C b : ℝ}
  (p : Schedule K R s h b) (F : ∀ i, R i → Matrix O I ℂ)

def select (j k : p.J) (z : Σ i, R i) := √(p.L z.1 z.2 j k) • F z.1 z.2

omit [Fintype I] [DecidableEq O] in
theorem selected_tp (t : ∀ i, ∑ r, (F i r)ᴴ * F i r = 1) (j : p.J) :
    ∑ k, ∑ z, (select p F j k z)ᴴ * select p F j k z = 1 := by
  simp only [select,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (p.cell _ _ _ _)]
  rw [Finset.sum_comm,Fintype.sum_sigma]
  simp only [← Finset.sum_smul,p.row,← Finset.smul_sum,t,p.total,one_smul]

omit [Fintype O] [DecidableEq O] [DecidableEq I] in
theorem selected_terms (a : ℝ) (Z : Matrix I I ℂ) (k : p.J) :
    (∑ j, p.w a j • ∑ z, select p F j k z * Z * (select p F j k z)ᴴ) =
      ∑ i, ∑ r, (∑ j, p.w a j * p.L i r j k) • (F i r * Z * (F i r)ᴴ) := by
  simp only [select,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (p.cell _ _ _ _),Finset.smul_sum]
  rw [Finset.sum_comm,Fintype.sum_sigma]
  simp only [Finset.sum_smul]

omit [DecidableEq O] [DecidableEq I] in
theorem selected_bound (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hx : X.PosSemidef) (hu : U.PosSemidef) (hc : 0 ≤ C)
    (l : ∀ i, sense (F i) (h i) (s i-a) X ≤ C • U) (k : p.J) :
    ∑ j, p.w a j • ∑ z, select p F j k z * X * (select p F j k z)ᴴ ≤
      (b*C) • (p.w a k • U) := by
  have w := p.positive a k
  rw [selected_terms]
  calc
    _ ≤ ∑ i, (p.w a k * p.q i k) • sense (F i) (h i) (s i-a) X := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sense,Finset.smul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [smul_smul,mul_assoc]
      exact smul_le_smul_of_nonneg_right (p.col a ha i r k) (hx.mul_mul_conjTranspose_same _).nonneg
    _ ≤ ∑ i, (p.w a k * p.q i k) • (C • U) :=
      Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (l i) (mul_nonneg w.le (p.nonneg i k))
    _ ≤ _ := by
      rw [← Finset.sum_smul,← Finset.mul_sum,smul_smul,smul_smul,
        mul_comm (b*C),← mul_assoc]
      exact smul_le_smul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.scale k) w.le) hc) hu.nonneg

omit [DecidableEq I] in
theorem select_limit (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hx : X.PosSemidef) (hu : U.PosSemidef) (hc : 0 ≤ C)
    (l : ∀ i, sense (F i) (h i) (s i-a) X ≤ C • U) :
    applyFamily (taggedKraus (select p F)) (X ⊗ₖ labelState (p.w a)) ≤
    (b*C) • (labelState (p.w a) ⊗ₖ U) := by
  have eq : X ⊗ₖ labelState (p.w a) = tagged (p.w a) (fun _ => X) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [tagged,labelState,diagonal_apply,mul_ite,mul_comm]
  have e : labelState (p.w a) ⊗ₖ U = named (p.w a) (fun _ => U) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [named,labelState,diagonal_apply,ite_mul]
  have z := grouped (select p F) (p.w a) (fun _ => X) (fun _ _ _ => 0) 0
  simp only [sense,mul_zero,exp_zero,one_smul] at z
  rw [eq,e,applyFamily,z,← tower_scale]
  exact tower_mono (selected_bound p F a ha hx hu hc l)

end AngleAssembly