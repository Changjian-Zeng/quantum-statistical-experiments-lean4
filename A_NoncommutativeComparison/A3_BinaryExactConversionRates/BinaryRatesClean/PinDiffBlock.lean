import PinDiffBand

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

variable {U : Type} [Fintype U] {P : U → Sq I} {V R : E → Sq I}

theorem diff_pinch (p : ProjectionFamily P)
    (ht : T.PosSemidef) (cmp : ∀ i, P i * T * P i ≤ a • P i) :
    T ≤ ((Fintype.card U : ℝ)*a) • (1:Sq I) := by
  cases isEmpty_or_nonempty U with
  | inl h =>
    have e : (0:Sq I) = 1 := by simpa using p.total
    rw [← Matrix.one_mul T,← e,Matrix.zero_mul,smul_zero]
  | inr h =>
    let c := (Fintype.card U : ℝ)
    have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
    have k (i : U) : P i * T + T * P i ≤ c⁻¹ • T + c • (a • P i) := by
      have l := inverse_square ht (P i) hc
      rw [p.herm,Matrix.mul_smul,Matrix.smul_mul] at l
      exact l.trans (add_le_add_right (smul_le_smul_of_nonneg_left (cmp i) hc.le) _)
    have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => k i
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
      p.total,Matrix.one_mul,Matrix.mul_one,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hc.ne',← Finset.smul_sum,← Finset.smul_sum,
      p.total,smul_smul] at e
    exact le_of_add_le_add_left e

theorem diff_split (p : ProjectionFamily P) (V : E → Sq I) (i : U) :
    P i * diffApply V 1 * P i =
      ∑ j, ∑ k, (P i * V k * P j) * (P i * V k * P j)ᴴ := by
  rw [Finset.sum_comm]
  simp only [diffApply,Matrix.mul_one,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,p.herm]
  apply Finset.sum_congr rfl
  intro k _
  have h (j : U) : P i * V k * P j * (P j * ((V k)ᴴ * P i)) =
      P i * V k * P j * ((V k)ᴴ * P i) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (P j) (P j), p.idem]
  simp only [h,← Matrix.sum_mul, ← Matrix.mul_sum,p.total,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem diff_slice_row (p : ProjectionFamily P) (ht : (Fintype.card U : ℝ) ≤ exp t)
    (hr : diffApply R 1 ≤ exp t • (1:Sq I))
    (hc : ∀ i j k, ∃ z : ℝ, 0 ≤ z ∧ z ≤ exp t ∧
      P i * V k * P j = z • (P i * R k * P j)) :
    diffApply V 1 ≤ exp (4*t) • (1:Sq I) := by
  apply le_trans (b:=((Fintype.card U:ℝ) * (exp t * exp t * exp t)) • (1:Sq I))
  · apply diff_pinch p (diffApply_pos _ Matrix.PosSemidef.one)
    intro i
    have l := (Matrix.le_iff.mp hr).mul_mul_conjTranspose_same (P i)
    rw [p.herm,Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,p.idem] at l
    rw [mul_smul]
    refine le_trans ?_ (smul_le_smul_of_nonneg_left l (by positivity))
    rw [diff_split p,diff_split p,Finset.smul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    obtain ⟨z,zp,zt,eq⟩ := hc i j k
    rw [eq,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    exact smul_le_smul_of_nonneg_right (mul_self_le_mul_self zp zt)
      (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
  · apply smul_le_smul_of_nonneg_right _ Matrix.PosSemidef.one.nonneg
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [← exp_add,← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)

theorem DiffSlice.both (q : DiffSlice H R t)
    (row : diffApply R 1 ≤ exp t • (1:Sq I)) (col : diffAdj R 1 ≤ exp t • (1:Sq I))
    (e : ∀ k, V k * H = H * R k) :
    diffApply V 1 ≤ exp (4*t) • (1:Sq I) ∧ diffAdj V 1 ≤ exp (4*t) • (1:Sq I) := by
  obtain ⟨D,_,P,m,p,ht,rfl,pm,cut⟩ := q
  have h (i j : D) (k : E) : ∃ z : ℝ, 0 ≤ z ∧ z ≤ exp t ∧
      P i * V k * P j = z • (P i * R k * P j) := by
    have g := congrArg (fun M : Sq I => P i * M * P j) (e k)
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (binEval P m),(eval_pair p m j).2,
      Matrix.mul_smul,← Matrix.mul_assoc,(eval_pair p m i).1,Matrix.smul_mul,Matrix.smul_mul] at g
    rcases le_or_gt (m i) (exp t * m j) with l|l
    · refine ⟨m i / m j,div_nonneg (pm _).le (pm _).le,(div_le_iff₀ (pm j)).mpr l,?_⟩
      rw [div_eq_inv_mul,mul_smul,← g,inv_smul_smul₀ (pm j).ne']
    · rw [cut i j k l,smul_zero] at g
      exact ⟨0,le_rfl,(exp_pos _).le,by rw [zero_smul]; exact
        (smul_eq_zero.mp g).resolve_left (pm j).ne'⟩
  refine ⟨diff_slice_row p ht row h,?_⟩
  have adj (G : E → Sq I) : diffAdj G 1 = diffApply (fun k => (G k)ᴴ) 1 := by
    simp only [diffAdj,diffApply,conjTranspose_conjTranspose]
  rw [adj] at col ⊢
  apply diff_slice_row p ht col
  intro i j k
  obtain ⟨z,zp,zt,eq⟩ := h j i k
  have g := congrArg Matrix.conjTranspose eq
  simp only [conjTranspose_mul,p.herm,conjTranspose_smul,star_trivial,← Matrix.mul_assoc] at g
  exact ⟨z,zp,zt,g⟩

end PinnedRates
#print axioms PinnedRates.DiffSlice.both
#print axioms PinnedRates.diff_pinch
#print axioms PinnedRates.diff_split
#print axioms PinnedRates.diff_slice_row