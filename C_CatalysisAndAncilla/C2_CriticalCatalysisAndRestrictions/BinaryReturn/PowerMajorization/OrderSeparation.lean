import PowerMajorization.Core

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def kernels (ι κ : Type) [Fintype κ] : Set (ι → κ → ℝ) :=
  {K | (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1}

theorem kernels_compact (ι κ : Type) [Fintype ι] [Fintype κ] : IsCompact (kernels ι κ) := by
  have e : kernels ι κ = Set.Icc (0 : ι → κ → ℝ) 1 ∩
      (⋂ i : ι, {K : ι → κ → ℝ | ∑ j, K i j = 1}) := by
    ext K
    simp only [kernels,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter]
    constructor
    · rintro ⟨nn,ht⟩
      refine ⟨⟨nn,?_⟩,ht⟩
      intro i j
      exact (Finset.single_le_sum (f := K i) (fun k _ => nn i k)
        (Finset.mem_univ j)).trans_eq (ht i)
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)

theorem kernels_convex (ι κ : Type) [Fintype κ] : Convex ℝ (kernels ι κ) := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hA.1 i j)) (mul_nonneg hb (hB.1 i j)),?_⟩
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hA.2,hB.2,mul_one,hab]

def transport (Y : BinaryClassicalExp ι) (κ : Type) :
    (ι → κ → ℝ) →ₗ[ℝ] (κ → ℝ) × (κ → ℝ) where
  toFun K := (fun j => ∑ i, Y.p i * K i j,fun j => ∑ i, Y.q i * K i j)
  map_add' A B := by ext <;> simp [mul_add,Finset.sum_add_distrib]
  map_smul' t A := by ext <;> simp [Finset.mul_sum,mul_left_comm]

theorem decision_coefficients (f : ((κ → ℝ) × (κ → ℝ)) →L[ℝ] ℝ) :
    ∃ a b : κ → ℝ, ∀ p q : κ → ℝ, f (p,q) = ∑ j, (a j * p j + b j * q j) := by
  classical
  let e (j : κ) : κ → ℝ := Pi.single j 1
  refine ⟨fun j => f (e j,0),fun j => f (0,e j),fun p q => ?_⟩
  have h : (p,q) = ∑ j, (p j • (e j,(0 : κ → ℝ)) + q j • ((0 : κ → ℝ),e j)) := by
    ext i <;> simp [e,Prod.fst_sum,Prod.snd_sum,Pi.single_apply,Finset.sum_apply,mul_ite]
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_add,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,mul_comm (p j),mul_comm (q j)]

theorem decision_sufficient (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ)
    (h : ∀ a b : κ → ℝ, ∃ g : ι → κ,
      ∑ j, (a j * X.p j + b j * X.q j) ≤ ∑ i, (a (g i) * Y.p i + b (g i) * Y.q i)) :
    Converts Y X := by
  classical
  let T := transport Y κ
  have mem : (X.p.val,X.q.val) ∈ T '' kernels ι κ := by
    by_contra hn
    have comp := (kernels_compact ι κ).image T.continuous_of_finiteDimensional
    obtain ⟨f,r,lt,gt⟩ := geometric_hahn_banach_closed_point
      ((kernels_convex ι κ).linear_image T) comp.isClosed hn
    obtain ⟨a,b,eq⟩ := decision_coefficients f
    obtain ⟨g,hg⟩ := h a b
    let K (i : ι) (j : κ) : ℝ := if j = g i then 1 else 0
    have hk : K ∈ kernels ι κ := by
      refine ⟨fun i j => ?_,fun i => ?_⟩
      · unfold K
        split <;> norm_num
      · simp [K]
    have hk' := lt _ ⟨K,hk,rfl⟩
    rw [eq] at gt
    change f (fun j => ∑ i, Y.p i * K i j,fun j => ∑ i, Y.q i * K i j) < r at hk'
    rw [eq] at hk'
    simp only [Finset.mul_sum,← Finset.sum_add_distrib] at hk'
    rw [Finset.sum_comm] at hk'
    have eq' (i : ι) :
        ∑ j, (a j * (Y.p i * K i j) + b j * (Y.q i * K i j)) =
          a (g i) * Y.p i + b (g i) * Y.q i := by
      rw [Finset.sum_eq_single (g i)]
      · simp [K]
      · intro j _ hj
        simp [K,hj]
      · simp
    simp_rw [eq'] at hk'
    exact (lt_irrefl r) ((gt.trans_le hg).trans hk')
  obtain ⟨K,⟨nn,tot⟩,eq⟩ := mem
  exact ⟨⟨K,nn,tot⟩,congrFun (congrArg Prod.fst eq),congrFun (congrArg Prod.snd eq)⟩

end PowerMajorization
