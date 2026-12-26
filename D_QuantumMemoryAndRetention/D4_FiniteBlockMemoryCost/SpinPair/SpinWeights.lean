import SpinCoordinates
import QuantumCommon.SpinSpaceCard

noncomputable section
namespace SpinGrouped
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon PairedTransfer InnerProductSpace
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 700000

variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I]

def vector (A : Matrix G G ℂ) (i : G) : Space G := WithLp.toLp 2 (Aᵀ i)

theorem vector_inner (A B : Matrix G G ℂ) (i j : G) :
    ⟪vector A i,vector B j⟫_ℂ = (Aᴴ * B) i j :=
  inner_matrix_col_col A B i j

theorem vector_orthonormal {A : Matrix G G ℂ} (hu : Aᴴ * A = 1) :
    Orthonormal ℂ (vector A) := by
  rw [orthonormal_iff_ite]
  simp [vector_inner,hu,Matrix.one_apply]

theorem coordinate_rank_one (v : Space G) (i j : G) :
    coordinates (rankOne ℂ v v) i j = star (v j) * v i := by
  rw [coordinates,LinearMap.toMatrix_apply]
  change (rankOne ℂ v v (EuclideanSpace.basisFun G ℂ j)) i = _
  rw [EuclideanSpace.basisFun_apply,rankOne_apply,EuclideanSpace.inner_single_right]
  simp

theorem spectral_form (A : Matrix G G ℂ) (w : G → ℝ) :
    mixture (vector A) w =
      operator G (A * diagonal (fun i => (w i : ℂ)) * Aᴴ) := by
  apply (operator G).symm.injective
  change (operator G).symm (mixture (vector A) w) = (operator G).symm (operator G _)
  rw [StarAlgEquiv.symm_apply_apply,← coordinates_square,mixture,coordinates_sum]
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinates_square,map_smul,← coordinates_square,Matrix.smul_apply,smul_eq_mul,
    coordinate_rank_one,mul_diagonal,conjTranspose_apply]
  change (w k:ℂ) * (star (A j k) * A i k) = _
  ring

variable {n : ℕ} {p : ℝ} {A : Matrix (spinSpace n) (spinSpace n) ℂ}

def weight (p : ℝ) (x : spinSpace n) := spinWeight p n x.1.val x.2.val
def density (p : ℝ) (A : Matrix (spinSpace n) (spinSpace n) ℂ) := A * spinRecord p n * Aᴴ

theorem weight_pos (hp : 0 < p) (hq : p < 1/2) (x : spinSpace n) :
    0 < weight p x := spin_weight_pos hp hq (by omega) (by omega)

theorem density_state (hp : 0 < p) (hq : p < 1/2) (hA : Aᴴ * A = 1) :
    IsQuantumState (density p A) := by
  refine ⟨(spin_record_state n hp.le (by linarith)).1.mul_mul_conjTranspose_same _,?_⟩
  rw [density,trace_mul_comm,← Matrix.mul_assoc,hA,Matrix.one_mul,spin_record_trace]

theorem density_eq (p : ℝ) (A : Matrix (spinSpace n) (spinSpace n) ℂ) :
    mixture (vector A) (weight p) = operator (spinSpace n) (density p A) :=
  spectral_form A (weight p)

theorem retained_le (hp : 0 < p) (hq : p < 1/2)
    (u : I ↪ spinSpace n) (A : Matrix (spinSpace n) (spinSpace n) ℂ) :
    mixture (vector A ∘ u) (weight p ∘ u) ≤ operator (spinSpace n) (density p A) := by
  rw [← density_eq,mixture,mixture]
  let F := fun x => (weight p x:ℂ) • rankOne ℂ (vector A x) (vector A x)
  apply le_trans (b := ∑ x ∈ Finset.univ.image u, F x)
  · rw [Finset.sum_image u.injective.injOn]
    exact le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro x _ _
  exact smul_nonneg (Complex.zero_le_real.mpr (weight_pos hp hq x).le)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self _))

def Keeps (p δ : ℝ) (u : I ↪ spinSpace n) : Prop :=
  ∀ x, x ∉ Set.range u → weight p x ≤ δ / ((n:ℝ)+1)^2

theorem cutoff_mass {δ : ℝ} {u : I ↪ spinSpace n} (hd : 0 ≤ δ) (h : Keeps p δ u) :
    1 - ∑ i, (weight p ∘ u) i ≤ δ := by
  have mass : ∑ x : spinSpace n, weight p x = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simpa only [spinRecord,trace_diagonal,weight] using spin_record_trace p n
  let S := Finset.univ.image u
  have tot := Finset.sum_compl_add_sum S (weight p)
  rw [mass, show ∑ i ∈ S, weight p i = ∑ i, (weight p ∘ u) i from
    Finset.sum_image u.injective.injOn] at tot
  rw [← eq_sub_of_add_eq tot]
  have count : (Sᶜ.card : ℝ) ≤ ((n:ℝ)+1)^2 := by
    have h₁ := Finset.card_le_univ Sᶜ
    rw [spin_space_card] at h₁
    have h₂ := h₁.trans (Nat.mul_le_mul (show n/2+1 ≤ n+1 by omega)
      (show n+1-n/2 ≤ n+1 by omega))
    rw [sq]
    exact_mod_cast h₂
  calc
    _ ≤ ∑ _x ∈ Sᶜ, δ / ((n:ℝ)+1)^2 := by
      refine Finset.sum_le_sum fun x hx => h x ?_
      simpa [S,Set.mem_range] using hx
    _ = (Sᶜ.card : ℝ) * (δ / ((n:ℝ)+1)^2) := by simp
    _ ≤ ((n:ℝ)+1)^2 * (δ / ((n:ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

end SpinGrouped
