import QuantumCommon.Select
import QuantumCommon.SignedTest
import QuantumCommon.CalibBoost

/-! Reports from finitely many binary tests on independent input blocks. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Filter
open scoped Topology
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] {X : τ → Matrix ι ι ℂ}

/-- A test for row t against row j, keeping exact zero if the support demands it. -/
theorem candidate_pair (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hs : ∀ E, BinaryEffect E → Selectable X (fun i => (E * X i).trace.re)) (t j : τ) :
    ∃ q : ℕ → τ → ℝ,
      (∀ n, Selectable X (q n)) ∧
      (∀ n i, 0 ≤ q n i ∧ q n i ≤ 1) ∧
      Tendsto (fun n => q n t) atTop (𝓝 1) ∧
      (j ≠ t → Tendsto (fun n => q n j) atTop (𝓝 0)) ∧
      (∀ n, q n j ≠ 0 → LinearMap.range (X t).mulVecLin ≤ LinearMap.range (X j).mulVecLin) := by
  by_cases h : j = t
  · subst j
    exact ⟨fun _ _ => 1, fun _ => select_one X, fun _ _ => ⟨zero_le_one,le_rfl⟩,
      tendsto_const_nhds, fun h => (h rfl).elim, fun _ _ => le_rfl⟩
  have htest : ∃ E, BinaryEffect E ∧ (E * X j).trace.re < (E * X t).trace.re ∧
      ((E * X j).trace.re ≠ 0 → LinearMap.range (X t).mulVecLin ≤
        LinearMap.range (X j).mulVecLin) := by
    by_cases hsub : LinearMap.range (X t).mulVecLin ≤ LinearMap.range (X j).mulVecLin
    · obtain ⟨E,he,hle⟩ := binary_distinguish (hx t) (hx j) (hi.ne (Ne.symm h))
      exact ⟨E,he,hle,fun _ => hsub⟩
    · obtain ⟨E,he,hp,hz⟩ := binary_support (hx t) (hx j) hsub
      exact ⟨E,he,hz.trans_lt hp,fun hn => (hn hz).elim⟩
  obtain ⟨E,he,hlt,hsub⟩ := htest
  obtain ⟨m,_,ht,hj⟩ := amplify_gap (he.prob (hx j)).1 hlt (he.prob (hx t)).2
  let q : ℕ → τ → ℝ := fun n i => 1 - (1 - (E * X i).trace.re^(n+1))^(m n)
  refine ⟨q, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · intro n
    exact select_compl (select_pow (select_compl (select_pow (hs E he) (n+1))) (m n))
  · intro n i
    obtain ⟨ha,hb⟩ := he.prob (hx i)
    have h0 := sub_nonneg.mpr (pow_le_one₀ ha hb (n := n+1))
    have h1 := sub_le_self (1 : ℝ) (pow_nonneg ha (n+1))
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1), sub_le_self _ (pow_nonneg h0 _)⟩
  · have hh := ht.const_sub 1
    rw [sub_zero] at hh
    exact hh
  · have hh := hj.const_sub 1
    rw [sub_self] at hh
    exact hh
  · intro n hn
    apply hsub
    intro heq
    apply hn
    simp [q,heq]

theorem select_all [DecidableEq τ] (q : τ → τ → ℝ)
    (hq : ∀ j, Selectable X (q j)) (s : Finset τ) :
    Selectable X (fun i => ∏ j ∈ s, q j i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun i => ∏ j ∈ (∅ : Finset τ), q j i) = (fun _ => (1 : ℝ)) by
      funext i; exact Finset.prod_empty]
    exact select_one X
  | @insert a s h ih =>
    have he : (fun i => ∏ j ∈ insert a s, q j i) =
        (fun i => q a i * ∏ j ∈ s, q j i) := funext fun _ => Finset.prod_insert h
    rw [he]
    intro δ _ _ A B ha hb
    exact select_mul (X := X) (p := q a) (q := fun i => ∏ j ∈ s, q j i) (hq a) ih ha hb

/-- One candidate test per label. The true label succeeds asymptotically,
and an incompatible label is rejected at every block size. -/
theorem recognize_rows [Fintype τ] [DecidableEq τ]
    (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hs : ∀ E, BinaryEffect E → Selectable X (fun i => (E * X i).trace.re)) :
    ∃ p : τ → ℕ → τ → ℝ, (∀ t n, Selectable X (p t n)) ∧
      (∀ t i, Tendsto (fun n => p t n i) atTop (𝓝 (if i=t then 1 else 0))) ∧
      (∀ t n i, p t n i ≠ 0 → LinearMap.range (X t).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      (∀ t n i, 0 ≤ p t n i ∧ p t n i ≤ 1) := by
  choose q hq hbd ht hj hsub using candidate_pair hx hi hs
  let p := fun (t : τ) (n : ℕ) (i : τ) => ∏ j, q t j n i
  have hpos (t n i) : 0 ≤ p t n i :=
    Finset.prod_nonneg (fun j _ => (hbd t j n i).1)
  have hle (t n i) : p t n i ≤ q t i n i := by
    unfold p
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (hbd t i n i).1
      (Finset.prod_le_one₀ (fun j _ => (hbd t j n i).1) (fun j _ => (hbd t j n i).2))
  refine ⟨p, fun t n => select_all (fun j => q t j n) (fun j => hq t j n) Finset.univ,
    ?_, ?_, fun t n i => ⟨hpos t n i, (hle t n i).trans (hbd t i n i).2⟩⟩
  · intro t i
    split
    · next h =>
        subst i
        have hlim := tendsto_finsetProd (f := fun j n => q t j n t) (a := fun _ => (1:ℝ))
          Finset.univ (fun j _ => ht t j)
        rw [Finset.prod_const_one] at hlim
        exact hlim
    · next h =>
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hj t i h)
          (fun n => hpos t n i) (fun n => hle t n i)
  · intro t n i hn
    exact hsub t i n (ne_of_gt ((lt_of_le_of_ne (hpos t n i) hn.symm).trans_le (hle t n i)))

end QuantumCommon
