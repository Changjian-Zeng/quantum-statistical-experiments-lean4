import DirectionalReturn.Scalar
import DirectionalReturn.Moment

noncomputable section
namespace DirectionalReturn
open Real Matrix SpectralReturn QuantumCommon FlagCriteria.Radius LatticeReturn BlockDiagMemory
open scoped Kronecker
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

theorem quarter_le (a b : Spec I) (ha : IsQuantumState a.op) (hb : IsQuantumState b.op) :
    quarter a b ≤ 1 := by
  let f : Fin 2 → Matrix I I ℂ := fun i => if i = 0 then a.op else b.op
  have tr (i) : (f i).trace = 1 := by unfold f; split; exact ha.2; exact hb.2
  obtain ⟨Φ,hΦ⟩ := exact_empty f f tr 1
  have e := hΦ 0
  have g := hΦ 1
  simp only [f,ite_true,one_ne_zero,ite_false] at e g
  have w : quarter (a.power 1) (b.power 1) ≤ quarter (a.power 0) (b.power 0) :=
    moment_mono _ _ _ _ (fun t ht => harmonic_mono _ _ _ _ Φ
      (by rw [Spec.power_op,Spec.power_op,e]) (by rw [Spec.power_op,Spec.power_op,g]) ht)
  simpa only [quarter_power,pow_one,pow_zero] using w

theorem cancel {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ}
    (a b : Spec I) (c d : Spec O) (ha : a.op = X 0) (hb : b.op = X 1)
    (hc : c.op = Y 0) (hd : d.op = Y 1) {r n m : ℕ} {K : Register r}
    (hk : PairwiseAux K) (hf : fixedBlocks X Y K n m) :
    (quarter a b)^n ≤ (quarter c d)^m := by
  obtain ⟨u,hu⟩ := has_spec (hk.2.1 0)
  obtain ⟨v,hv⟩ := has_spec (hk.2.1 1)
  have hp := quarter_pos u v (mass_pos u v (by rw [hu]; exact hk.2.1 0)
    (by rw [hv]; exact hk.2.1 1) (by rw [hu,hv]; exact hk.2.2 0 1))
  obtain ⟨Φ,hΦ⟩ := hf
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← quarter_power,← quarter_power,← quarter_join,← quarter_join]
  apply moment_mono
  intro t ht
  apply harmonic_mono _ _ _ _ Φ _ _ ht
  · rw [Spec.join_op,Spec.join_op,Spec.power_op,Spec.power_op,ha,hc,hu]
    exact hΦ 0
  rw [Spec.join_op,Spec.join_op,Spec.power_op,Spec.power_op,hb,hd,hv]
  exact hΦ 1

def reverseBound (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    (∀ n m : ℕ, plainBlocks Y X n m → (m:ℝ) ≤ ρ * n) ∧
    (∀ n m r : ℕ, ∀ K : Register r, PairwiseAux K → fixedBlocks Y X K n m →
      (m:ℝ) ≤ ρ * n) ∧
    ∀ r ∈ eventualRates (fun n m => ∃ l : ℕ, ∃ K : Register l,
      PairwiseAux K ∧ fixedBlocks Y X K n m), r ≤ ρ

theorem inverse {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ}
    (a b : Spec I) (c d : Spec O) (ha : a.op = X 0) (hb : b.op = X 1)
    (hc : c.op = Y 0) (hd : d.op = Y 1)
    (hp : 0 < quarter a b) (gap : quarter a b < quarter c d) (le : quarter c d ≤ 1) :
    reverseBound X Y := by
  have neg := log_neg hp (gap.trans_le le)
  have pos := hp.trans gap
  let ρ := log (quarter c d)/log (quarter a b)
  have h₀ : 0 ≤ ρ := div_nonneg_of_nonpos (log_nonpos pos.le le) neg.le
  have h₁ : ρ < 1 := (div_lt_iff_of_neg neg).mpr (by rw [one_mul]; exact log_lt_log hp gap)
  have ceil (n m r : ℕ) (K : Register r) (hk : PairwiseAux K) (hf : fixedBlocks Y X K n m) :
      (m:ℝ) ≤ ρ * n := by
    have g := log_le_log (pow_pos pos n) (cancel c d a b hc hd ha hb hk hf)
    rw [log_pow,log_pow] at g
    unfold ρ
    rw [div_mul_eq_mul_div,le_div_iff_of_neg neg,mul_comm (log _)]
    exact g
  obtain ⟨L,hl⟩ := CommonReturn.singleton
  refine ⟨ρ,h₀,h₁,fun n m w => ceil n m _ L hl (exact_kron w (exact_id L)),ceil,?_⟩
  rintro r ⟨_,g⟩
  apply eventual_le_block_bound _ g
  rintro _ ⟨n,m,hn,⟨l,K,hk,hf⟩,rfl⟩
  exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr (ceil n m l K hk hf)

end DirectionalReturn
