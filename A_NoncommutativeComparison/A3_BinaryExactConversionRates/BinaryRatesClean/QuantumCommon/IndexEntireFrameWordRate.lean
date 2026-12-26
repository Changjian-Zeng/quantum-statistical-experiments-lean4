import QuantumCommon.IndexEntireFrameAlign

/-! Reciprocal rates constrain every ordered relative moment when a single
forward block attains the ratio. No commutativity is assumed. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m p q : ℕ} {r : ℝ} {F G : ℕ → ℕ → Prop}

theorem indexWordTrace_quadratic (u i : τ) (hx : ∀ j, State (X j)) :
    indexWordTrace (X u) X [i,i] = (indexQuadratic (X u) (X i) : ℂ) := by
  have hr := (hx u).1
  have he : indexWordTrace (X u) X [i,i] =
      (X i * (mpow (X u) (-1/2) * mpow (X u) (-1/2)) * X i).trace := by
    obtain ⟨_,h₁,h₂,_⟩ := mean_sqrt_products hr
    simp only [indexWordTrace,indexWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Matrix.mul_one,indexRelative,← Matrix.mul_assoc,h₁,Matrix.one_mul]
    rw [Matrix.mul_assoc _ (mpow (X u) (-1/2)) (mpow (X u) (1/2)),h₂,Matrix.mul_one]
  have hv := (index_word_square u i hx).symm.trans (index_word_single u i hx 2)
  change indexWordTrace (X u) X [i,i] =
    ((X i * (mpow (X u) (-1/2) * mpow (X u) (-1/2)) * X i).trace.re : ℂ)
  rw [← he,hv,Complex.ofReal_re]

theorem indexRate_word_square (u : τ) (hx : ∀ j, State (X j)) (hy : ∀ j, State (Y j))
    (hr : 0 < r) (hf : ∀ a b, F a b → witnessBlocks u X Y a b)
    (hg : ∀ a b, G a b → witnessBlocks u Y X a b)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    (hq : 0 < q) (he : r = (p:ℝ) / q) (i : τ) :
    indexWordTrace (X u) X [i,i] ^ q = indexWordTrace (Y u) Y [i,i] ^ p := by
  have hx' := indexState_quantum hx
  have hy' := indexState_quantum hy
  have h := indexRate_quadratic u i hx' hy' (hx u).1 (hx i).1 (hy u).1 (hy i).1
    hr hf hg hl hk
  have ha := zero_lt_one.trans_le ((mean_pair_state (hx u).1 (hx u).2 (hx' i)).trans
    (indexQuadratic_comparison (hx u).1 (hx i).1.1).1)
  have hb := zero_lt_one.trans_le ((mean_pair_state (hy u).1 (hy u).2 (hy' i)).trans
    (indexQuadratic_comparison (hy u).1 (hy i).1.1).1)
  rw [indexWordTrace_quadratic u i hx,indexWordTrace_quadratic u i hy,← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  apply (indexLog_eq_iff (pow_pos ha _) (pow_pos hb _)).mp
  rw [Real.log_pow,Real.log_pow,h,he,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem index_attained_multiple (hc : Nat.Coprime p q) (hq : 0 < q) (hn : 0 < n)
    (he : (p:ℝ) / q = (m:ℝ) / n) :
    ∃ k : ℕ, 0 < k ∧ n = q*k ∧ m = p*k := by
  have e : p*n = m*q := by
    exact_mod_cast (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0)
      (by positivity : (n:ℝ) ≠ 0)).mp he
  have h : q ∣ n := hc.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left q m)
  obtain ⟨k,rfl⟩ := h
  refine ⟨k,Nat.pos_of_ne_zero (fun h => by simp [h] at hn),rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hq
  rw [← e,mul_assoc,Nat.mul_comm k q]

theorem indexRate_word_attained [Fintype τ] (u : τ) (hx : ∀ j, State (X j))
    (hy : ∀ j, State (Y j)) (hr : 0 < r)
    (hf : ∀ a b, F a b → witnessBlocks u X Y a b)
    (hg : ∀ a b, G a b → witnessBlocks u Y X a b)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    (hc : Nat.Coprime p q) (hq : 0 < q) (he : r = (p:ℝ)/q)
    (hn : 0 < n) (ha : r = (m:ℝ)/n) (h : indexCovered X Y n m) (l : List τ) :
    indexWordTrace (X u) X l ^ q = indexWordTrace (Y u) Y l ^ p := by
  obtain ⟨k,hk',en,em⟩ := index_attained_multiple hc hq hn (he.symm.trans ha)
  rw [en,em] at h
  exact index_word_ratio u hx hy (indexRate_word_square u hx hy hr hf hg hl hk hq he) hk' h l

theorem indexRate_words [Fintype τ] (a b : τ) (hx : ∀ j, State (X j)) (hy : ∀ j, State (Y j))
    (hne : X a ≠ X b) (hr : 0 < r) (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    (hn : 0 < n) (ha : r = (m:ℝ)/n) (h : F n m) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
      0 < p ∧ p < Fintype.card I ∧ 0 < q ∧ q < Fintype.card J ∧
      ∀ (u : τ) (l : List τ), indexWordTrace (X u) X l ^ q = indexWordTrace (Y u) Y l ^ p := by
  have f := fun u => (indexPolicy_between u hf).2
  have g := fun u => (indexPolicy_between u hg).2
  obtain ⟨p,q,hc,he,hp,hp',hq,hq'⟩ := indexRate_coprime a b
    (indexState_quantum hx) (indexState_quantum hy) (hx a).1 (hx b).1 (hy a).1 (hy b).1
    hne hr (f a) (g a) hl hk
  exact ⟨p,q,hc,he,hp,hp',hq,hq',fun u =>
    indexRate_word_attained u hx hy hr (f u) (g u) hl hk hc hq he hn ha (hf.2 n m h)⟩

end QuantumCommon
