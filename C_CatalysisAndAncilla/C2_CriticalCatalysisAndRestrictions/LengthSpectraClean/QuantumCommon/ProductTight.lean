import QuantumCommon.TailSpectrum

/-! A tight product bound for two requests, with the same pair of source and
target experiments fixed throughout. The upper witnesses commute, whereas the
lower bound permits singular noncommuting pairwise nonorthogonal auxiliaries. -/
namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {p q d : ℕ} {X Y : Experiment 2 d}

theorem LengthPeriod.product_costs (per : LengthPeriod S (p*q) 0)
    (hp : 0 < p) (hq : 0 < q) (cop : Nat.Coprime p q) :
    minCatDim S p = q ∧ minCatDim S q = p ∧
    minCatDim S (p+q) = p*q ∧ minCatDim S 1 = p*q := by
  have left : Nat.Coprime p (p+q) := by
    change Nat.gcd p (p+q) = 1
    rw [Nat.add_comm p q, Nat.gcd_add_self_right]
    exact cop
  have right : Nat.Coprime q (p+q) := by
    change Nat.gcd q (p+q) = 1
    rw [Nat.gcd_add_self_right]
    exact cop.symm
  have sum : Nat.gcd (p*q) (p+q) = 1 := left.mul_left right
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [per.cost _ (Nat.zero_le _), Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp]
  · rw [per.cost _ (Nat.zero_le _), Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hq]
  · rw [per.cost _ (Nat.zero_le _), sum, Nat.div_one]
  · simp [per.cost 1 (Nat.zero_le _)]

/-- Exact one-request cost in the commuting faithful class and also in
the pairwise nonorthogonal class. -/
def RequestCost (X Y : Experiment 2 d) (n b : ℕ) : Prop :=
  (∃ K : Experiment 2 b, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧ fixedBlocks X Y K n n) ∧
  ∀ c, ∀ K : Experiment 2 c, PairwiseAux K → fixedBlocks X Y K n n → b ≤ c

theorem Realizes.request_cost (r : Realizes S X Y) (n : ℕ) (hn : 0 < n) :
    RequestCost X Y n (minCatDim S n) :=
  ⟨r.witness n hn, fun _ K => r.lower n hn K⟩

structure ProductTight (X Y : Experiment 2 d) (p q : ℕ) : Prop where
  left : RequestCost X Y p q
  right : RequestCost X Y q p
  sum : RequestCost X Y (p+q) (p*q)
  joint : ∀ c, ∀ K : Experiment 2 c, PairwiseAux K →
    fixedBlocks X Y K p p → fixedBlocks X Y K q q → p*q ≤ c
  all : ∃ K : Experiment 2 (p*q), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
    ∀ n, fixedBlocks X Y K n n

theorem Realizes.product_tight (r : Realizes S X Y) (per : LengthPeriod S (p*q) 0)
    (hp : 0 < p) (hq : 0 < q) (cop : Nat.Coprime p q) : ProductTight X Y p q := by
  obtain ⟨l, u, s, a⟩ := per.product_costs hp hq cop
  have hs : RequestCost X Y (p+q) (p*q) := s ▸ r.request_cost (p+q) (by omega)
  refine ⟨l ▸ r.request_cost p hp, u ▸ r.request_cost q hq, hs, ?_, ?_⟩
  · intro c K hk f g
    have st := fixed_stable X Y K (fun i => (r.hx i).2) (fun i => (r.hy i).2)
    exact hs.2 c K hk (st.add f g)
  · rw [← a]
    obtain ⟨K, hk, hc, hf⟩ := r.family_witness 1 (by decide) (fun _ => True)
      (fun m _ => ⟨m, 0, S.zero_mem, by simp⟩)
    exact ⟨K, hk, hc, fun n => hf n trivial⟩

/-- Arbitrarily large coprime optimal costs multiply when a common auxiliary
is required. Its dimension already suffices to cover all lengths. -/
theorem product_tight (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (cop : Nat.Coprime p q) :
    ∃ S : AddSubmonoid ℕ, LengthPeriod S (p*q) 0 ∧
    ∃ d, ∃ X Y : Experiment 2 d, Realizes S X Y ∧ ProductTight X Y p q := by
  let S : AddSubmonoid ℕ :=
    { carrier := {n | p*q ∣ n}
      zero_mem' := dvd_zero _
      add_mem' := fun hx hy => dvd_add hx hy }
  have per : LengthPeriod S (p*q) 0 := ⟨Nat.mul_pos hp hq, fun _ h => h, fun _ _ h => h⟩
  obtain ⟨d, X, Y, r⟩ := realize_lengths S per.nontrivial
  exact ⟨S, per, d, X, Y, r, r.product_tight per hp hq cop⟩

theorem adjacent_product_tight (p : ℕ) (hp : 2 ≤ p) :
    ∃ S : AddSubmonoid ℕ, LengthPeriod S (p*(p+1)) 0 ∧
    ∃ d, ∃ X Y : Experiment 2 d, Realizes S X Y ∧ ProductTight X Y p (p+1) := by
  apply product_tight p (p+1) (by omega) (by omega)
  change Nat.gcd p (p+1) = 1
  rw [Nat.add_comm p 1, Nat.gcd_add_self_right, Nat.gcd_one_right]

/-- Compare adaptive versus committed bounds on exactly the same two requests. -/
theorem ProductTight.bounds (a : ProductTight X Y p q) (b : ℕ) :
    ((∀ n, n = p ∨ n = q → ∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
        fixedBlocks X Y K n n) ↔ max p q ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n, n = p ∨ n = q → fixedBlocks X Y K n n) ↔ p*q ≤ b) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨i, hi, I, hI, f⟩ := h p (.inl rfl)
    obtain ⟨j, hj, J, hJ, g⟩ := h q (.inr rfl)
    exact max_le ((a.right.2 j J hJ g).trans hj) ((a.left.2 i I hI f).trans hi)
  · intro h n hn
    rcases hn with rfl | rfl
    · obtain ⟨K, hk, _, f⟩ := a.left.1
      exact ⟨_, le_of_max_le_right h, K, faithful_aux_pairwise hk, f⟩
    · obtain ⟨K, hk, _, f⟩ := a.right.1
      exact ⟨_, le_of_max_le_left h, K, faithful_aux_pairwise hk, f⟩
  · rintro ⟨c, hc, K, hk, f⟩
    exact (a.joint c K hk (f _ (.inl rfl)) (f _ (.inr rfl))).trans hc
  · intro h
    obtain ⟨K, hk, _, f⟩ := a.all
    exact ⟨_, h, K, faithful_aux_pairwise hk, fun n _ => f n⟩

/-- Exact bound criterion for a pure arithmetic progression. The common
divisor must cover *every* requested length, even if T is finite. -/
def FullIndex (T : ℕ → Prop) (g b : ℕ) : Prop :=
  ∃ h : ℕ, h ∣ g ∧ g/h ≤ b ∧ ∀ n, T n → h ∣ n

theorem Realizes.full_demand {g : ℕ} (r : Realizes S X Y) (per : LengthPeriod S g 0)
    (T : ℕ → Prop) (b : ℕ) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n, T n → fixedBlocks X Y K n n) ↔ FullIndex T g b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n, T n → fixedBlocks X Y K n n) ↔ FullIndex T g b) := by
  have lower : (∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n, T n → fixedBlocks X Y K n n) → FullIndex T g b := by
    rintro ⟨_, hb, K, hk, f⟩
    obtain ⟨h, _, u, hd, le⟩ := r.period_lower per hk
    exact ⟨h, hd, le.trans hb, fun n hn => u.divides n (f n hn)⟩
  have upper : FullIndex T g b → ∃ c ≤ b, ∃ K : Experiment 2 c,
      FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧ ∀ n, T n → fixedBlocks X Y K n n := by
    rintro ⟨h, hd, hb, f⟩
    have hh := Nat.pos_of_dvd_of_pos hd per.pos
    have eq : minCatDim S h = g/h := by
      rw [per.cost h (Nat.zero_le _), Nat.gcd_eq_right hd]
    refine ⟨_, eq.le.trans hb, r.family_witness h hh T ?_⟩
    intro n hn
    obtain ⟨t, ht⟩ := f n hn
    exact ⟨t, 0, S.zero_mem, by simpa using ht⟩
  refine ⟨⟨lower, ?_⟩, ⟨?_, upper⟩⟩
  · intro h
    obtain ⟨c, hb, K, hk, _, f⟩ := upper h
    exact ⟨c, hb, K, faithful_aux_pairwise hk, f⟩
  · rintro ⟨c, hb, K, hk, _, f⟩
    exact lower ⟨c, hb, K, faithful_aux_pairwise hk, f⟩

end QuantumCommon
