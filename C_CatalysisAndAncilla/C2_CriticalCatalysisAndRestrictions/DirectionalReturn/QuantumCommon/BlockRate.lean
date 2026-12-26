import QuantumCommon.Threshold

/-! Finite ratios and rates required at *all* sufficiently large input lengths.
The operational assumptions apply to one fixed feasibility relation. -/
namespace QuantumCommon

/-- The rate uses integer outputs, and the input threshold may depend on the rate. -/
def EventuallyFloor (F : ℕ → ℕ → Prop) (r : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F n ⌊r * n⌋₊

def blockSlopes (F : ℕ → ℕ → Prop) : Set ℝ :=
  {v | ∃ n m : ℕ, 0 < n ∧ F n m ∧ v = (m:ℝ) / n}

def eventualRates (F : ℕ → ℕ → Prop) : Set ℝ :=
  {r | 0 ≤ r ∧ EventuallyFloor F r}

/-- Concatenate any two feasible blocks, discard output copies, and allow empty output. -/
structure BlockStable (F : ℕ → ℕ → Prop) : Prop where
  empty : ∀ n, F n 0
  add : ∀ {n m k l}, F n m → F k l → F (n+k) (m+l)
  down : ∀ {n m k}, F n m → k ≤ m → F n k

variable {F : ℕ → ℕ → Prop} {a r : ℝ}

/-- Even without a closure assumption, eventual floor feasibility cannot beat
a uniform upper bound on finite slopes. -/
theorem eventual_le_block_bound (ha : a ∈ upperBounds (blockSlopes F))
    (hr : EventuallyFloor F r) : r ≤ a := by
  obtain ⟨N,hr⟩ := hr
  by_contra! h
  have hd : 0 < r - a := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (1 / (r - a)))
  obtain ⟨hnN, hnδ⟩ := max_lt_iff.mp hn
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hnδ
  have hnat : 0 < n := by exact_mod_cast hn'
  have hb : (⌊r * n⌋₊:ℝ) / n ≤ a :=
    ha ⟨n,_,hnat,hr n (by exact_mod_cast hnN.le),rfl⟩
  have hbig := (div_lt_iff₀ hd).mp hnδ
  have hfloor := Nat.lt_floor_add_one (r * n)
  have hs := (div_le_iff₀ hn').mp hb
  linarith

/-- A closed linear threshold includes the endpoint with floor rounding. -/
theorem linear_eventual_iff (ha : 0 ≤ a)
    (hf : ∀ n m, F n m ↔ (m : ℝ) ≤ a * n) (r : ℝ) :
    EventuallyFloor F r ↔ r ≤ a := by
  constructor
  · apply eventual_le_block_bound
    rintro v ⟨n,m,hn,h,rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr ((hf n m).mp h)
  · intro h
    refine ⟨0,fun n _ => (hf n _).mpr ?_⟩
    apply (Nat.le_floor_iff (mul_nonneg ha (Nat.cast_nonneg n))).mp
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

theorem repeat_block (hs : BlockStable F) {n m : ℕ} (h : F n m) (k : ℕ) :
    F (n*k) (m*k) := by
  induction k with
  | zero => simpa using hs.empty 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact hs.add ih h

/-- Repeat a single good block and ignore the bounded remainder. -/
theorem eventual_of_better_block (hs : BlockStable F) {n m : ℕ} (hn : 0 < n)
    (h : F n m) (hr : 0 ≤ r) (hv : r < (m:ℝ)/n) : EventuallyFloor F r := by
  have hd : 0 < (m:ℝ) - r*n :=
    sub_pos.mpr ((lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hv)
  obtain ⟨q,hq⟩ := exists_nat_gt (r*n / ((m:ℝ) - r*n))
  refine ⟨q*n,fun k hk => ?_⟩
  have hu : q ≤ k/n := (Nat.le_div_iff_mul_le hn).mpr hk
  have hw := (div_lt_iff₀ hd).mp
    (lt_of_lt_of_le hq (show (q:ℝ) ≤ (↑(k/n : ℕ):ℝ) by exact_mod_cast hu))
  have hrem : (↑(k%n : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.mod_lt k hn).le
  have he : (↑(k%n : ℕ) : ℝ) + n * (↑(k/n : ℕ):ℝ) = k := by
    exact_mod_cast Nat.mod_add_div k n
  have hl : r*k ≤ (↑(m*(k/n) : ℕ):ℝ) := by
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hrem hr, congrArg (r * ·) he]
  have hfull := hs.add (hs.empty (k%n)) (repeat_block hs h (k/n))
  rw [Nat.mod_add_div, zero_add] at hfull
  apply hs.down hfull
  exact_mod_cast (Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg k))).trans hl

/-- Equality of upper bounds also covers the unbounded-rate case. -/
theorem block_upper_eq (hs : BlockStable F) :
    upperBounds (blockSlopes F) = upperBounds (eventualRates F) := by
  ext b
  constructor
  · intro hb _ h
    exact eventual_le_block_bound hb h.2
  · intro hb
    have hb0 : 0 ≤ b :=
      hb ⟨le_rfl,0,fun n _ => by simpa using hs.empty n⟩
    rintro v ⟨n,m,hn,h,rfl⟩
    by_contra! hlt
    obtain ⟨r,hbr,hrv⟩ := exists_between hlt
    exact hbr.not_ge (hb ⟨hb0.trans hbr.le, eventual_of_better_block hs hn h
      (hb0.trans hbr.le) hrv⟩)

theorem block_lub_iff (hs : BlockStable F) :
    IsLUB (blockSlopes F) a ↔ IsLUB (eventualRates F) a := by
  unfold IsLUB
  rw [block_upper_eq hs]

/-- This characterization places no requirement on the critical rate itself. -/
theorem block_limit_iff (hs : BlockStable F) :
    IsLUB (blockSlopes F) a ↔
      0 ≤ a ∧
      (∀ r : ℝ, 0 ≤ r → r < a → EventuallyFloor F r) ∧
      (∀ r : ℝ, a < r → ¬ EventuallyFloor F r) := by
  have hz : (0:ℝ) ∈ eventualRates F := ⟨le_rfl,0,fun n _ => by simpa using hs.empty n⟩
  constructor
  · intro h
    have h' := (block_lub_iff hs).mp h
    refine ⟨h'.1 hz,?_,fun _ hr he => hr.not_ge (eventual_le_block_bound h.1 he)⟩
    intro b hb hba
    by_contra hfail
    apply hba.not_ge
    apply h.2
    rintro _ ⟨n,m,hn,hm,rfl⟩
    exact le_of_not_gt fun hlt => hfail (eventual_of_better_block hs hn hm hb hlt)
  · rintro ⟨_,hlo,hhi⟩
    apply (block_lub_iff hs).mpr
    refine ⟨fun r hr => le_of_not_gt fun hlt => hhi r hlt hr.2,?_⟩
    intro b hb
    by_contra! hba
    obtain ⟨r,hbr,hra⟩ := exists_between hba
    have hr := (hb hz).trans hbr.le
    exact hbr.not_ge (hb ⟨hr,hlo r hr hra⟩)

/-- Parallel repetition and output removal follow from a linear cutoff. -/
theorem linear_stable (ha : 0 ≤ a)
    (hf : ∀ n m, F n m ↔ (m : ℝ) ≤ a * n) : BlockStable F := by
  constructor
  · intro n
    apply (hf n 0).mpr
    rw [Nat.cast_zero]
    exact mul_nonneg ha (Nat.cast_nonneg n)
  · intro n m k l h g
    apply (hf _ _).mpr
    rw [Nat.cast_add, Nat.cast_add, mul_add]
    exact add_le_add ((hf _ _).mp h) ((hf _ _).mp g)
  · intro n m k h g
    exact (hf _ _).mpr ((Nat.cast_le.mpr g).trans ((hf _ _).mp h))

/-- A true linear cutoff realizes its own endpoint, even when no
positive finite input has exactly that slope. -/
theorem linear_rate_max (ha : 0 ≤ a)
    (hf : ∀ n m, F n m ↔ (m : ℝ) ≤ a * n) : IsGreatest (eventualRates F) a :=
  ⟨⟨ha,(linear_eventual_iff ha hf a).mpr le_rfl⟩,
    fun r hr => (linear_eventual_iff ha hf r).mp hr.2⟩

/-- A finite endpoint may be attained on a subsequence and still fail
the all-large-length floor requirement. -/
def parityBlocks (n m : ℕ) : Prop := m ≤ n ∧ (m < n ∨ n % 2 = 0)

theorem parity_stable : BlockStable parityBlocks := by
  constructor
  · intro n
    unfold parityBlocks
    omega
  · intro n m k l h g
    unfold parityBlocks at *
    omega
  · intro n m k h g
    unfold parityBlocks at *
    omega

theorem endpoint_counterexample :
    IsGreatest (blockSlopes parityBlocks) 1 ∧ IsLUB (eventualRates parityBlocks) 1 ∧
      ¬ EventuallyFloor parityBlocks 1 := by
  have hg : IsGreatest (blockSlopes parityBlocks) 1 := by
    refine ⟨⟨2,2,by decide,by unfold parityBlocks; decide,by norm_num⟩,?_⟩
    rintro v ⟨n,m,hn,h,rfl⟩
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
    rw [one_mul]
    exact_mod_cast h.1
  refine ⟨hg,(block_lub_iff parity_stable).mp hg.isLUB,?_⟩
  rintro ⟨N,hN⟩
  have hu := hN (2*N+1) (by omega)
  rw [one_mul,Nat.floor_natCast] at hu
  unfold parityBlocks at hu
  omega

end QuantumCommon

