import QuantumCommon.CornerFamily
import QuantumCommon.OrbitPhysicalNormalize

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open CatalystCenterPetz
variable {N k : ℕ} {σ : Type} {d : Fin N → ℝ}
    {X : σ → Matrix (Fin N) (Fin N) ℂ} {E A B : Matrix (Fin N) (Fin N) ℂ}
/-- A resolution of the identity by small matrices in the joint commutant.
The summands need not be projections, positive, or mutually commuting. -/
def smallResolution (k : ℕ) (X : σ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ r, ∃ K : Fin r → Matrix (Fin N) (Fin N) ℂ, (∀ j, K j ∈ rowComm X) ∧
    (∀ j, (K j).rank ≤ k) ∧ ∑ j, K j = 1

theorem resolution_bounds_minimal (hx : ∀ i, (X i).IsHermitian)
    (h : smallResolution k X) (he : IsMinProjIn (rowComm X) E) : E.rank ≤ k := by
  obtain ⟨r,K,hc,hr,hu⟩ := h
  have hh : ∃ j, E * K j * E ≠ 0 := by
    by_contra! hz
    apply he.2.1
    calc
      E = E * (∑ j, K j) * E := by rw [hu,mul_one,he.1.2.2]
      _ = 0 := by rw [Matrix.mul_sum,Matrix.sum_mul];exact Finset.sum_eq_zero (fun j _ => hz j)
  obtain ⟨j,hj⟩ := hh
  let c := trace (E * K j * E) / trace E
  have heq : E * K j * E = c • E := minProj_corner_eq_smul (rowComm_subalg hx) he (hc j)
  have hn : c ≠ 0 := fun hz => hj (heq.trans (by rw [hz,zero_smul]))
  have hev : (c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)) * (E * K j * E) = E := by
    rw [smul_mul, one_mul, heq, inv_smul_smul₀ hn]
  exact (congrArg Matrix.rank hev.symm).le.trans
    ((rank_mul_le_right _ _).trans ((memory_factor_rank E (K j) E).trans (hr j)))

theorem minimal_resolution (hn : 0 < N) (hx : ∀ i, (X i).IsHermitian)
    (h : ∀ E, IsMinProjIn (rowComm X) E → E.rank ≤ k) : smallResolution k X := by
  obtain ⟨S⟩ := exists_starSubalgSkeleton hn (rowComm_subalg hx)
  exact ⟨S.m,S.p,fun j => (S.p_min j).1.1,fun j => h _ (S.p_min j),S.p_sum⟩

theorem resolution_rank (hx : ∀ i, (X i).IsHermitian) (h : smallResolution k X) :
    RankExact k X X := by
  obtain ⟨r,K,hc,hr,hu⟩ := h
  refine rankExact_normalize X K ?_ hr hx (fun j => hc j)
  intro x hn
  by_contra! hz
  apply hn
  calc
    x = (∑ j, K j) *ᵥ x := by rw [hu,one_mulVec]
    _ = 0 := by rw [sum_mulVec];exact Finset.sum_eq_zero (fun j _ => hz j)

theorem resolution_rotate (U : Matrix (Fin N) (Fin N) ℂ)
    (hv : Uᴴ * U = 1) (h : smallResolution k (fun i => Uᴴ * X i * U)) :
    smallResolution k X := by
  obtain ⟨r,K,hc,hr,hu⟩ := h
  have hw : U * Uᴴ = 1 := mul_eq_one_comm.mp hv
  refine ⟨r,fun j => U * K j * Uᴴ,?_,fun j => (memory_factor_rank _ _ _).trans (hr j),?_⟩
  · intro j i
    have he := congrArg (fun Z => U * Z * Uᴴ) (hc j i)
    simp only [Matrix.mul_assoc] at he
    rw [← Matrix.mul_assoc U Uᴴ,hw,one_mul,mul_one] at he
    simpa only [Matrix.mul_assoc] using he
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,hu,mul_one,hw]

end QuantumCommon
