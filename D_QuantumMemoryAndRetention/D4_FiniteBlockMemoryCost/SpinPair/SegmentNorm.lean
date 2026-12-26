import SegmentPoints

noncomputable section
namespace SegmentProjection
open GroupWidth GroupSampling Finset
open scoped InnerProductSpace

variable {m p : ℕ} [NeZero p] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : ℤ → E}

def rotated (e : ℤ → E) (a t : Fin p) (i : Fin m) :=
  e (point a (segment m a i) (residue i a + t))

theorem rotated_inner (he : Standard m p e) (a t : Fin p) (i j : Fin m) :
    ⟪rotated e a t i,rotated e a t j⟫_ℂ = if i=j then 1 else 0 := by
  unfold rotated
  rw [he _ _ (point_inside a i _).1 (point_inside a i _).2
    (point_inside a j _).1 (point_inside a j _).2]
  exact if_congr ((rotated_injective (m := m) a t).eq_iff) rfl rfl

theorem rotated_norm (he : Standard m p e) (a t : Fin p) (x : Fin m → ℂ) :
    ‖∑ i, x i • rotated e a t i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have ht : Orthonormal ℂ (rotated e a t : Fin m → E) :=
    orthonormal_iff_ite.mpr (rotated_inner he a t)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),ht.inner_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem block_rotated (a : Fin p) (i : Fin m) :
    block e a (segment m a i) = (p : ℂ)⁻¹ • ∑ t, rotated e a t i := by
  unfold block rotated
  congr 1
  exact (Equiv.sum_comp (Equiv.addLeft (residue i a)) (fun r => e (point a (segment m a i) r))).symm

theorem block_contracting (he : Standard m p e) (a : Fin p) :
    Contracting (segment m a) (block e a) := by
  intro x
  let y := fun t : Fin p => ∑ i, x i • rotated e a t i
  have id : ∑ i, x i • block e a (segment m a i) = (p : ℂ)⁻¹ • ∑ t, y t := by
    simp only [block_rotated,smul_sum,y]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => smul_comm _ _ _
  let B := Real.sqrt (∑ i, ‖x i‖^2)
  have s : B^2 = ∑ i, ‖x i‖^2 := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have ht (t : Fin p) : ‖y t‖ ≤ B := by
    have e' : ‖y t‖^2 = B^2 := (rotated_norm he a t x).trans s.symm
    exact le_of_sq_le_sq e'.le (Real.sqrt_nonneg _)
  rw [id,← s]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  rw [inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => ht t).trans ?_)
  simp

end SegmentProjection
