import DcReportVote
import QuantumCommon.Operational
import QuantumCommon.SignedBound
import QuantumErasure.Stochastic

namespace DirectionalCalibration
open Matrix BlockDiagMemory QuantumCommon Finset

variable {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    {X : T → Matrix I I ℂ}

omit [Fintype T] [DecidableEq T] in
theorem report_channel {b : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {p : T → D → ℝ}
    (h : Exact (fun i => tensorPowerMat (X i) b)
      (fun i => diagonal (fun a => (p i a : ℂ))))
    (k : ℕ) (K : D → (Fin k → D) → ℝ)
    (hK : ∀ a w, 0 ≤ K a w) (hs : ∀ w, ∑ a, K a w = 1) :
    Exact (fun i => tensorPowerMat (X i) (k*b))
      (fun i => diagonal (fun a => ((∑ w, K a w * law (p i) k w : ℝ) : ℂ))) := by
  obtain ⟨Φ,hΦ⟩ := exact_power h k
  obtain ⟨Ψ,hΨ⟩ := QuantumErasure.stochastic_channel K hK hs
  refine ⟨Ψ.comp (relabel (flatWord I k b) (Equiv.refl _) Φ),fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [CPTPMap.comp_apply,tensor_flatten,relabel_apply,hΦ,law_diag]
  exact hΨ _

theorem report_blocks {b : ℕ} {p : T → (Unit ⊕ T) → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a,p i a = 1)
    (ha : ∀ i, 15/16 ≤ p i (.inr i))
    (hd : ∀ i j, p i (.inr j) ≠ 0 →
      LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin)
    (h : Exact (fun i => tensorPowerMat (X i) b)
      (fun i => diagonal (fun a => (p i a : ℂ))))
    (k : ℕ) :
    ∃ q : T → (Unit ⊕ T) → ℝ, (∀ i a, 0 ≤ q i a) ∧ (∀ i, ∑ a,q i a = 1) ∧
      (∀ i, 1 - (1/2 : ℝ)^k ≤ q i (.inr i)) ∧
      (∀ i j, q i (.inr j) ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) (k*b))
        (fun i => diagonal (fun a => (q i a : ℂ))) := by
  obtain ⟨f,hf,hf'⟩ := majority_rule k (.inl () : Unit ⊕ T)
  let K (a : Unit ⊕ T) (w : Fin k → Unit ⊕ T) : ℝ := if f w = a then 1 else 0
  have hn : ∀ a w, 0 ≤ K a w := by intros; unfold K; split <;> norm_num
  have ht : ∀ w, ∑ a, K a w = 1 := by intro w; simp [K]
  refine ⟨fun i a => ∑ w, K a w * law (p i) k w, ?_, ?_, ?_, ?_, report_channel h k K hn ht⟩
  · intro i a
    exact sum_nonneg fun w _ => mul_nonneg (hn a w) (law_nonneg _ k (hp i) w)
  · intro i
    rw [sum_comm]
    simp only [← sum_mul,ht,one_mul,law_sum _ _ (hs i)]
  · exact fun i => vote_error f hf _ (p i) (hp i) (hs i) (ha i)
  · intro i j hne
    obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨he,hw'⟩ := mul_ne_zero_iff.mp hw
    have hv : f w = .inr j := by
      by_contra hh
      exact he (by simp [K,hh])
    obtain ⟨t,ht'⟩ := hf' w (by simp [hv])
    apply hd i j
    intro hz
    exact hw' (prod_eq_zero (mem_univ t) (by rw [ht',hv,hz]))

end DirectionalCalibration
