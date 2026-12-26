import QuantumCommon.Pairs
import QuantumCommon.EdgeCritical
import QuantumCommon.CrossTarget

/-! A reflecting nearest-neighbor channel. Bit 1 records the step
to the left and bit 0 the step to the right. The two boundary conditions
ensure no probability leaves the auxiliary interval. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1400000
variable {D : ℕ} {p t : Fin D → ℝ} {x u : ℝ}

def chainKernel (t : Fin D → ℝ) (z : Fin D) (o : Fin 2 × Fin D) : ℝ :=
  if o.1 = 0 then (if z.val+1 = o.2.val then 1 - t z else 0)
  else if o.2.val+1 = z.val then t z else 0

theorem chainKernel_nn (ht : ∀ z, t z ∈ Set.Icc (0:ℝ) 1) (z : Fin D)
    (o : Fin 2 × Fin D) : 0 ≤ chainKernel t z o := by
  unfold chainKernel
  split <;> split
  · exact sub_nonneg.mpr (ht z).2
  · exact le_rfl
  · exact (ht z).1
  · exact le_rfl

theorem chainKernel_sum (h₀ : ∀ z, z.val = 0 → t z = 0)
    (h₁ : ∀ z, z.val+1 = D → t z = 1) (z : Fin D) :
    ∑ o, chainKernel t z o = 1 := by
  have hr : ∑ i, chainKernel t z (0,i) = 1-t z := by
    by_cases hz : z.val+1 = D
    · simp [chainKernel,h₁ z hz]
    let j : Fin D := ⟨z.val+1,by omega⟩
    rw [Finset.sum_eq_single j]
    · simp [chainKernel,j]
    · intro i _ hij
      have hne : z.val+1 ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [chainKernel,hne]
    · simp
  have hl : ∑ i, chainKernel t z (1,i) = t z := by
    by_cases hz : z.val = 0
    · simp [chainKernel,h₀ z hz]
    let j : Fin D := ⟨z.val-1,by omega⟩
    rw [Finset.sum_eq_single j]
    · have hj : j.val+1 = z.val := by unfold j; simp; omega
      simp [chainKernel,hj]
    · intro i _ hij
      have hne : i.val+1 ≠ z.val := fun h => hij (Fin.ext (by unfold j; simp; omega))
      simp [chainKernel,hne]
    · simp
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,hr,hl,sub_add_cancel]

def chainMean (p t : Fin D → ℝ) (o : Fin 2 × Fin D) :=
  ∑ z, p z * chainKernel t z o

theorem chainMean_state (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (ht : ∀ z, t z ∈ Set.Icc (0:ℝ) 1) (h₀ : ∀ z, z.val = 0 → t z = 0)
    (h₁ : ∀ z, z.val+1 = D → t z = 1) :
    IsQuantumState (diagLaw (chainMean p t)) := by
  apply diagonal_state
  · exact fun o => Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (chainKernel_nn ht i o)
  · unfold chainMean
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,chainKernel_sum h₀ h₁,mul_one,sp]

theorem chainMean_eq (p t : Fin D → ℝ) :
    ∑ z, (p z:ℂ) • diagLaw (chainKernel t z) = diagLaw (chainMean p t) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagLaw,chainMean,Matrix.sum_apply]
  · simp [diagLaw,h,Matrix.sum_apply]

theorem chainMean_bound (hp : ∀ i, 0 < p i) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (h₀ : ∀ i j : Fin D, i.val+1 = j.val → x*p i*(1-t i) ≤ u*p j)
    (h₁ : ∀ i j : Fin D, i.val+1 = j.val → x*p j*t j ≤ (1-u)*p i) :
    (bernState u ⊗ₖ diagLaw p - (x:ℂ) • diagLaw (chainMean p t)).PosSemidef := by
  rw [bernState,diagLaw,diagLaw,diagonal_kronecker_diagonal,← diagonal_smul,
    diagonal_sub,posSemidef_diagonal_iff]
  rintro ⟨b,j⟩
  change (0:ℂ) ≤ (bernLaw u b:ℂ) * (p j:ℂ) - (x:ℂ)*(chainMean p t (b,j):ℂ)
  rw [sub_nonneg,← Complex.ofReal_mul,← Complex.ofReal_mul]
  suffices h : x * chainMean p t (b,j) ≤ bernLaw u b * p j by exact_mod_cast h
  fin_cases b
  · change x * (∑ i, p i * chainKernel t i (0,j)) ≤ u*p j
    by_cases hz : j.val = 0
    · have he : ∀ i : Fin D, i.val+1 ≠ j.val := by intro i; omega
      simpa [chainKernel,he] using mul_nonneg hu.1 (hp j).le
    let i : Fin D := ⟨j.val-1,by omega⟩
    have hi : i.val+1 = j.val := by unfold i; simp; omega
    rw [Finset.sum_eq_single i]
    · simpa [chainKernel,hi,mul_assoc] using h₀ i j hi
    · intro k _ hki
      have hne : k.val+1 ≠ j.val := fun h => hki (Fin.ext (by omega))
      simp [chainKernel,hne]
    · simp
  · change x * (∑ i, p i * chainKernel t i (1,j)) ≤ (1-u)*p j
    by_cases hz : j.val+1 = D
    · have he : ∀ i : Fin D, j.val+1 ≠ i.val := by intro i; omega
      simpa [chainKernel,he] using mul_nonneg (sub_nonneg.mpr hu.2) (hp j).le
    let i : Fin D := ⟨j.val+1,by omega⟩
    have hi : j.val+1 = i.val := rfl
    rw [Finset.sum_eq_single i]
    · simpa [chainKernel,hi,mul_assoc] using h₁ j i hi
    · intro k _ hki
      have hne : j.val+1 ≠ k.val := fun h => hki (Fin.ext h.symm)
      simp [chainKernel,hne]
    · simp

end QuantumCommon
