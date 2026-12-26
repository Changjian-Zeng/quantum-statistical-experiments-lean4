import JointDelivery
import QuantumCommon.OrbitUpper

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype T] {k : ℕ}

/-- On the complementary subspace the two rows have orthogonal supports.
The joint eigenbasis supplies rank-one tests independently of its dimension. -/
theorem complement_tests {X : Fin 2 → Matrix I I ℂ} (hx : ∀ i, (X i).IsHermitian)
    {B : Matrix I I ℂ} (hb : B.IsHermitian) (hbb : B * B = B)
    (hc : ∀ i, B * X i = X i * B) (h0 : B * (X 0 * X 1) = 0) :
    ∃ A : I → Matrix I I ℂ, (∑ j, A j = B) ∧ (∀ j, (A j).rank ≤ 1) ∧
      ∀ j i, A j * X i = X i * A j := by
  let Y := fun i => B * X i
  have hy (i) : (Y i).IsHermitian := by
    unfold Y IsHermitian
    rw [conjTranspose_mul,(hx i).eq,hb.eq,hc]
  have hz : Y 0 * Y 1 = 0 := by
    unfold Y
    rw [← Matrix.mul_assoc,Matrix.mul_assoc B (X 0),← hc,← Matrix.mul_assoc,hbb,
      Matrix.mul_assoc,h0]
  have hw : Y 1 * Y 0 = 0 := by
    simpa only [conjTranspose_mul,(hy 0).eq,(hy 1).eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose hz
  have com (i j) : Commute (Y i) (Y j) := by
    change Y i * Y j = Y j * Y i
    fin_cases i <;> fin_cases j <;> simp [hz,hw]
  obtain ⟨U,hu,hv,diag⟩ := joint_unitary hy com
  refine ⟨fun j => B * projector U j * B,?_,?_,?_⟩
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,projector_resolution hv,Matrix.mul_one,hbb]
  · intro j
    obtain ⟨P,Q,fac⟩ := projector_factor U j 0
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [fac]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width P).trans_eq (by simp))
  intro j i
  obtain ⟨z,hz'⟩ := diag i
  have e := projector_commutes hu hv hz' j
  have l : B * Y i = Y i := by unfold Y; rw [← Matrix.mul_assoc,hbb]
  have r : Y i * B = Y i := by unfold Y; rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,hbb]
  calc
    B * projector U j * B * X i = B * (projector U j * Y i) * B := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc B (projector U j * Y i),Matrix.mul_assoc _ (Y i),r,
        Matrix.mul_assoc]
    _ = X i * (B * projector U j * B) := by
      rw [e,← Matrix.mul_assoc B (Y i),l,← Matrix.mul_assoc,← Matrix.mul_assoc,← hc]

theorem detection {X : Fin 2 → Matrix I I ℂ} {Q : Fin 2 → Matrix J J ℂ}
    (hx : ∀ i, (X i).IsHermitian) (hq : ∀ i, (Q i).IsHermitian)
    (V : Matrix I J ℂ) (hv : Vᴴ * V = 1) (he : ∀ i, X i * V = V * Q i)
    (ho : V * Vᴴ * (X 0 * X 1) = X 0 * X 1)
    (K : T → Matrix J J ℂ) (hn : ∀ x, x ≠ 0 → ∃ t, K t *ᵥ x ≠ 0)
    (hk : 1 ≤ k) (hr : ∀ t, (K t).rank ≤ k)
    (hcom : ∀ t i, K t * Q i = Q i * K t) : RankExact k X X := by
  let B := 1 - V * Vᴴ
  have bh : B.IsHermitian := by
    unfold B IsHermitian
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose]
  have bb : B * B = B := by
    unfold B
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one,sub_self,sub_zero]
  have he' (i) : Vᴴ * X i = Q i * Vᴴ := by
    simpa only [conjTranspose_mul,(hx i).eq,(hq i).eq] using
      congrArg Matrix.conjTranspose (he i)
  have bc (i) : B * X i = X i * B := by
    unfold B
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_assoc,he',← Matrix.mul_assoc,← he,Matrix.mul_assoc]
  have bz : B * (X 0 * X 1) = 0 := by
    unfold B
    rw [Matrix.sub_mul,Matrix.one_mul,ho,sub_self]
  obtain ⟨A,ha,har,hac⟩ := complement_tests hx bh bb bc bz
  let L : T ⊕ I → Matrix I I ℂ := Sum.elim (fun t => V * K t * Vᴴ) A
  apply rankExact_normalize X L _ _ hx
  · rintro (t|j) i
    · change V * K t * Vᴴ * X i = X i * (V * K t * Vᴴ)
      rw [Matrix.mul_assoc,he',← Matrix.mul_assoc,Matrix.mul_assoc V,hcom,
        ← Matrix.mul_assoc,← he]
      simp only [Matrix.mul_assoc]
    exact hac j i
  · intro x nx
    by_cases h : Vᴴ *ᵥ x = 0
    · by_contra! no
      have zero : B *ᵥ x = 0 := by
        rw [← ha,Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun j _ => no (.inr j)
      rw [show B = 1 - V * Vᴴ from rfl,sub_mulVec,one_mulVec,← mulVec_mulVec,h,mulVec_zero,
        sub_zero] at zero
      exact nx zero
    obtain ⟨t,ht⟩ := hn _ h
    refine ⟨.inl t,fun e => ht ?_⟩
    change (V * K t * Vᴴ) *ᵥ x = 0 at e
    have z := congrArg (fun u => Vᴴ *ᵥ u) e
    simp only [mulVec_zero,mulVec_mulVec,← Matrix.mul_assoc,hv,Matrix.one_mul] at z
    rwa [mulVec_mulVec]
  · rintro (t|j)
    · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (hr t))
    exact (har j).trans hk

end OrbitFlags

#print axioms OrbitFlags.complement_tests
#print axioms OrbitFlags.detection
