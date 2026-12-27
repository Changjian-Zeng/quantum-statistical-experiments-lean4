import CtTrimPolar

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem trim_precompose (P : CPMap I J) (W : Sq I) :
    ∃ Q : CPMap I J, Q.krausSum = Wᴴ * P.krausSum * W ∧
      (∀ X, Q.apply X = P.apply (W * X * Wᴴ)) ∧
      ∃ h : Q.krausLen = P.krausLen, ∀ r,
        Q.kraus r = P.kraus (Fin.cast h r) * W := by
  refine ⟨⟨P.krausLen, fun i => P.kraus i * W⟩,?_,?_,rfl,fun _ => rfl⟩
  · simp only [CPMap.krausSum,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
  intro X
  simp only [CPMap.apply,conjTranspose_mul,Matrix.mul_assoc]

theorem trim_complement (E : Sq I) (hs : Eᴴ = E) (hi : E * E = E) :
    ‖1-E‖ ≤ 1 := by
  have h : (1-E)ᴴ * (1-E) = 1-E := by
    rw [conjTranspose_sub,conjTranspose_one,hs,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  have ht := (1-E).l2_opNorm_conjTranspose_mul_self
  rw [h] at ht
  nlinarith

theorem trim_effect_delta (P : CPMap I J) (hp : P.krausSum ≤ 1) (W : Sq I)
    (hw : ‖W‖ ≤ 1) {δ : ℝ} (he : ‖KCol P * (1-W)‖ ≤ δ) :
    ‖P.krausSum - Wᴴ * P.krausSum * W‖ ≤ 2*δ := by
  let K := KCol P
  have hk : ‖K‖ ≤ 1 := column_limit hp
  have hd : ‖K-K*W‖ ≤ δ := by rwa [Matrix.mul_sub,Matrix.mul_one] at he
  have ht : ‖K * W‖ ≤ 1 := (l2_opNorm_mul K W).trans ((mul_le_mul hk hw (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  have hd' : 0 ≤ δ := (norm_nonneg _).trans hd
  have e : P.krausSum - Wᴴ * P.krausSum * W =
      Kᴴ * (K-K*W) + (K-K*W)ᴴ * (K*W) := by
    rw [← column_gram,conjTranspose_sub,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
      sub_add_sub_cancel]
    simp only [K,Matrix.mul_assoc]
  rw [e,two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (l2_opNorm_mul _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul hk hd (norm_nonneg _) zero_le_one).trans (one_mul _).le
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_mul hd ht (norm_nonneg _) hd').trans (mul_one _).le

theorem trim_branch [Finite T] (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : Finset T,
    ∀ (J : Type) [Fintype J] [DecidableEq J] (P : CPMap (Fin n → I) J), P.krausSum ≤ 1 →
    ∀ η : ℝ, 0 ≤ η → (∀ i ∈ s, (P.apply (tensorPowerMat (X i) n)).trace.re ≤ η) →
    ∀ δ : ℝ, 0 < δ → C^n * √η ≤ δ →
    ∃ Q : CPMap (Fin n → I) J,
      (∀ ρ, Q.apply ρ = P.apply ((1-SpanCut X n s) * ρ * (1-SpanCut X n s)ᴴ)) ∧
      (∀ i ∈ s, Q.apply (tensorPowerMat (X i) n) = 0) ∧
      ‖KCol P * SpanCut X n s‖ ≤ C^n * √η ∧
      ‖P.krausSum - Q.krausSum‖ ≤ 2*δ ∧
      ∀ ρ, IsQuantumState ρ → SplitCost (P.apply ρ - Q.apply ρ) (2*δ) := by
  obtain ⟨C,hC,h⟩ := trim_column_bound X hx
  refine ⟨C,hC,?_⟩
  intro n hn s J _ _ P hp η hη ht δ hd hu
  let E := SpanCut X n s
  let W := 1-E
  have he := h n hn s _ (KCol P) η hη (fun i hi => by rw [column_gram,← P.apply_trace]; exact ht i hi)
  obtain ⟨Q,hq,hq',_⟩ := trim_precompose P W
  have hw : ‖W‖ ≤ 1 := trim_complement _ (ortho_spec _).1 (ortho_spec _).2.1
  have hδ : ‖KCol P * (1-W)‖ ≤ δ := by rw [show 1-W = E by unfold W; abel]; exact he.trans hu
  refine ⟨Q,hq',?_,he,?_,?_⟩
  · intro i hi
    rw [hq']
    unfold W E
    rw [Matrix.sub_mul,Matrix.one_mul,trim_column_kills X n s i hi,
      sub_self,Matrix.zero_mul,P.apply_zero]
  · rw [hq]
    exact trim_effect_delta _ hp _ hw hδ
  intro ρ hρ
  rw [hq']
  apply trim_polar_bound P W ρ hρ hd _ hδ
  rw [Matrix.mul_add,Matrix.mul_one]
  have h' : ‖KCol P * W‖ ≤ 1 :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul (column_limit hp) hw (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  exact (norm_add_le _ _).trans (by linarith [column_limit hp])

end CentralTargetRates
