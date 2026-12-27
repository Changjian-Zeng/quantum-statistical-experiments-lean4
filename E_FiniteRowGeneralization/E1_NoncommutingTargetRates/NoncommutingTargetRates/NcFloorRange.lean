import NcFloorOrder

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

omit [DecidableEq Q] in
theorem floor_p_iff (M : Sq (U ⊕ Q)) :
    FloorP U Q * M = M ↔ ∀ j : Q, ∀ i, M (.inr j) i = 0 := by
  constructor
  · intro h j i
    rw [← h]
    simp [Matrix.mul_apply,Fintype.sum_sum_type]
  intro h
  ext (j|j) i
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  simp [Matrix.mul_apply,Fintype.sum_sum_type,h]

theorem floor_k_out (M : Sq (U ⊕ Q)) (h : FloorK U Q *ᵥ FloorVec M = FloorVec M) :
    ∃ z : ℂ, M = FloorP U Q * M + z • (1 - FloorP U Q) := by
  let q := FloorVec (1 - FloorP U Q)
  let z := ((Fintype.card Q:ℝ)⁻¹ : ℝ) • (star q ⬝ᵥ FloorVec M)
  rw [add_mulVec,floor_h_mulvec,smul_mulVec,floor_vec_act,← smul_assoc] at h
  refine ⟨z,?_⟩
  ext j i
  exact (congrFun h (i,j)).symm

theorem floor_combo {D : Type} [Fintype D] {x y : D → ℂ} {H K : Sq D}
    (hx : K *ᵥ x = x) (hy : H *ᵥ y = y) (hh : K * H = H) (z : ℂ) :
    K *ᵥ (z • x + y) = z • x + y := by
  have hh' : K *ᵥ y = y := by rw [← hy,Matrix.mulVec_mulVec,hh]
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,hx,hh']

theorem floor_vec_combo {D : Type} (M N : Sq D) (z : ℂ) :
    FloorVec (z • M + N) = z • FloorVec M + FloorVec N := rfl

theorem floor_k_iff (M : Sq (U ⊕ Q)) :
    FloorK U Q *ᵥ FloorVec M = FloorVec M ↔
      ∃ (z : ℂ) (N : Sq (U ⊕ Q)), M = z • (1 : Sq (U ⊕ Q)) + N ∧ FloorP U Q * N = N := by
  constructor
  · intro h
    obtain ⟨z,he⟩ := floor_k_out U Q M h
    refine ⟨z,FloorP U Q * M - z • FloorP U Q,?_,?_⟩
    · exact he.trans (by rw [smul_sub]; abel)
    rw [Matrix.mul_sub,← Matrix.mul_assoc,floor_p_idem,Matrix.mul_smul,floor_p_idem]
  rintro ⟨z,N,rfl,hN⟩
  have hh : FloorH U Q *ᵥ FloorVec N = FloorVec N := by rw [floor_h_mulvec,hN]
  rw [floor_vec_combo]
  exact floor_combo (floor_kv U Q) hh (floor_kh U Q) z

theorem floor_range_fixed {D : Type} [Fintype D] {K : Sq D} (h : K*K = K) (v : D → ℂ) :
    v ∈ LinearMap.range K.mulVecLin ↔ K *ᵥ v = v := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [mulVecLin_apply,Matrix.mulVec_mulVec,h]
  exact fun hv => ⟨v,hv⟩

theorem floor_choi_support [Nonempty U] {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (M : Sq (U ⊕ Q)) :
    FloorVec M ∈ LinearMap.range (choiOnPairs (FloorMap U Q γ)).mulVecLin ↔
      ∃ (z : ℂ) (N : Sq (U ⊕ Q)), M = z • (1 : Sq (U ⊕ Q)) + N ∧
        ∀ j : Q, ∀ i, N (.inr j) i = 0 := by
  rw [floor_range_eq U Q hg hg',floor_range_fixed (floor_k_idem U Q),floor_k_iff]
  simp only [floor_p_iff]

end NoncommutingTargetRates
