import LieMemoryCancellation

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {d e n m : ℕ}

theorem entries_derivative {A : ℂ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} :
    HasDerivAt A X 0 ↔ ∀ i j, HasDerivAt (fun z => A z i j) (X i j) 0 := by
  simp only [hasDerivAt_iff_tendsto_slope]
  constructor
  · intro h i j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  intro h
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

theorem site_entry_product (i : Fin n) (X : Space d) (x y : TensorWord d n) :
    siteMatrix i X x y =
      (∏ j ∈ Finset.univ.erase i, (1 : Space d) (x j) (y j)) * X (x i) (y i) := by
  rw [site_wordProduct]
  simp only [wordProduct,Matrix.of_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

theorem tensor_derivative (n : ℕ) {A : ℂ → Space d} {X : Space d}
    (ha : A 0 = 1) (h : HasDerivAt A X 0) :
    HasDerivAt (fun z => tensorPowerMat (A z) n) (tensorMatrix n X) 0 := by
  apply entries_derivative.mpr
  intro x y
  have he (i : Fin n) : HasDerivAt (fun z => A z (x i) (y i)) (X (x i) (y i)) 0 :=
    entries_derivative.mp h _ _
  have ht := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i z => A z (x i) (y i)) (f' := fun i => X (x i) (y i)) (fun i _ => he i)
  simpa only [tensorPowerMat_apply,tensor_expand,Matrix.sum_apply,site_entry_product,
    ha,smul_eq_mul] using ht

theorem assisted_derivative (n : ℕ) {A : ℂ → Space d} {X : Space d}
    {C : ℂ → Matrix α α ℂ} {K : Matrix α α ℂ}
    (ha : A 0 = 1) (hc : C 0 = 1) (h : HasDerivAt A X 0) (k : HasDerivAt C K 0) :
    HasDerivAt (fun z => tensorPowerMat (A z) n ⊗ₖ C z) (jointGenerator n X K) 0 := by
  apply entries_derivative.mpr
  rintro ⟨i,u⟩ ⟨j,v⟩
  have ht := (entries_derivative.mp (tensor_derivative n ha h) i j).mul
    (entries_derivative.mp k u v)
  rw [ha,hc,tensorPowerMat_one] at ht
  exact ht

theorem doubled_generator (n : ℕ) {A : ℂ → Space d} {X : Space d}
    {C : ℂ → Matrix α α ℂ} {K : Matrix α α ℂ}
    (ha : A 0 = 1) (hc : C 0 = 1) (h : HasDerivAt A X 0) (k : HasDerivAt C K 0) :
    (2:ℂ) • deriv (fun z => tensorPowerMat (A z) n ⊗ₖ C z) 0 =
      jointGenerator n ((2:ℂ) • X) ((2:ℂ) • K) := by
  rw [(assisted_derivative n ha hc h k).deriv]
  simp only [jointGenerator,factorSum,map_smul,smul_kronecker,kronecker_smul,smul_add]


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def doubledField (A : Ω → ℂ → Matrix ι ι ℂ) (y : Ω) := (2:ℂ) • deriv (A y) 0

def productPath (n : ℕ) (A : Ω → ℂ → Space d) (C : Ω → ℂ → Matrix α α ℂ)
    (y : Ω) (z : ℂ) := tensorPowerMat (A y z) n ⊗ₖ C y z

def normalizedField (A : Ω → ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ y, A y 0 = 1 ∧ DifferentiableAt ℂ (A y) 0

omit [MeasurableSpace Ω] in
theorem field_expansion (n : ℕ) {A : Ω → ℂ → Space d} {C : Ω → ℂ → Matrix α α ℂ}
    (ha : normalizedField A) (hc : normalizedField C) :
    doubledField (productPath n A C) = alongGenerator n (doubledField A) (doubledField C) := by
  funext y
  exact doubled_generator n (ha y).1 (hc y).1 (ha y).2.hasDerivAt (hc y).2.hasDerivAt

theorem derivative_cancellation [NeZero d] [NeZero e]
    {A : Ω → ℂ → Space d} {B : Ω → ℂ → Space e} {C : Ω → ℂ → Matrix α α ℂ}
    {ω : Matrix α α ℂ} (hω : IsFaithfulState ω)
    {Φ : CPTPMap (TensorWord d n × α) (TensorWord e m × α)}
    (ha : normalizedField A) (hb : normalizedField B) (hc : normalizedField C)
    (hi : Integrable (doubledField A) μ) (hj : Integrable (doubledField B) μ)
    (hx : (∫ y, doubledField A y ∂μ).IsHermitian)
    (hy : (∫ y, doubledField B y ∂μ).IsHermitian)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n
      (gibbs (∫ y, doubledField A y ∂μ)) ω)) = ω) :
    let X := ∫ y, doubledField A y ∂μ
    let Y := ∫ y, doubledField B y ∂μ
    let R := jointState n (gibbs X) ω
    let S := jointState m (gibbs Y) ω
    let D := traceDeficit Φ R S (doubledField (productPath m B C))
      (doubledField (productPath n A C))
    Integrable D μ ∧ (∫ y, D y ∂μ) = (n:ℝ)*logOffset X - (m:ℝ)*logOffset Y := by
  rw [field_expansion n ha hc,field_expansion m hb hc]
  exact cancel_gibbs (doubledField C) hω hj hi hy hx fixed

end LieMemory
