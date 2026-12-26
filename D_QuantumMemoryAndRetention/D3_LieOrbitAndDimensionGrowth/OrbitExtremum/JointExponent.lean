import PulseMemory
import JointRepeat

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {h d f p q : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f} {r : ℝ}

theorem exchange_cost (hy : ∀ i, IsFaithfulState (Y i))
    (F : Exact (copies X q) (copies Y p)) (R : Exact (copies Y p) (copies X q)) :
    cost false X q q ≤ cost false Y p p := by
  obtain ⟨k,hk⟩ := optimal false hy (le_refl p)
  obtain ⟨Φ,hΦ⟩ := F
  rcases hk with ⟨Ψ,hr,hΨ⟩ | ⟨h,_⟩
  · apply cost_le
    refine ⟨k,Or.inl (chain ⟨Ψ.comp Φ,fun j => ?_,fun i => ?_⟩ R)⟩
    · exact (rank_mul_le_left _ _).trans (hr (finProdFinEquiv.symm j).1)
    · rw [CPTPMap.comp_apply,hΦ,hΨ]
  contradiction

theorem exchange_degree {e g : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hq : 0 < q)
    (h : ∀ L : ℕ, c * (((q*L:ℕ):ℝ)+1)^e ≤ C * (((p*L:ℕ):ℝ)+1)^g) :
    e ≤ g := by
  by_contra! hg
  obtain ⟨L,hL⟩ := exists_nat_gt (C * ((p:ℝ)+1)^g / c)
  let x := ((q*L:ℕ):ℝ) + 1
  have h₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₂ : (L:ℝ) ≤ ((q*L:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left L hq
  have h₃ : C * ((p:ℝ)+1)^g < c * x := by
    rw [mul_comm c,← div_lt_iff₀ hc]
    exact hL.trans_le (h₂.trans (le_add_of_nonneg_right zero_le_one))
  have h₄ : ((p*L:ℕ):ℝ)+1 ≤ ((p:ℝ)+1)*x := by
    rw [Nat.cast_mul,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (h₂.trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)) h₁
  have pos : 0 < x := zero_lt_one.trans_le h₁
  have bad : c * x^e < c * x^e := calc
    _ ≤ C * (((p*L:ℕ):ℝ)+1)^g := h L
    _ ≤ C * (((p:ℝ)+1)*x)^g := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₄ _) hC.le
    _ = C * ((p:ℝ)+1)^g * x^g := by rw [mul_pow,mul_assoc]
    _ < c * x * x^g := mul_lt_mul_of_pos_right h₃ (pow_pos pos _)
    _ = c * x^(g+1) := by rw [pow_succ',mul_assoc]
    _ ≤ c * x^e := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hg) hc.le
  exact lt_irrefl _ bad

theorem exchange_exponent_le (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (a b : Fin h) (hq : 0 < q) (F : Exact (copies X q) (copies Y p))
    (R : Exact (copies Y p) (copies X q)) : exponent X a ≤ exponent Y b := by
  obtain ⟨c,_,hc,_,lo⟩ := bounded_loss (faithful_memory hx a false) 0
  obtain ⟨_,C,_,hC,hi⟩ := faithful_memory hy b false
  apply exchange_degree (p := p) hc hC hq
  intro L
  have h := exchange_cost hy (repeat_exact hx F L) (repeat_exact hy R L)
  exact (lo _ _ (le_refl _) (by simp)).1.trans
    ((Nat.cast_le.mpr h).trans (hi _ _ (le_refl _)).2)

theorem ExchangeBlocks.same_exponent (ex : ExchangeBlocks X Y r)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (a b : Fin h) : exponent X a = exponent Y b := by
  obtain ⟨p,q,hp,hq,_,_,_,_,F,R⟩ := ex
  exact le_antisymm (exchange_exponent_le hx hy a b hq F R)
    (exchange_exponent_le hy hx b a hp R F)

end LieMemory
