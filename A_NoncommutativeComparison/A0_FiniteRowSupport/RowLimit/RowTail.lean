import RowSpectrum

noncomputable section
namespace RowTail
open QuantumCommon RowLists ListSpectrum RowSpectrum CatalystCenterPetz Filter
open scoped Classical ENNReal
set_option maxHeartbeats 1800000
variable {P : ℕ → ℕ → Prop} {T : Type} {X Y : Table T} {n m : ℕ} {r : ℝ}


theorem floor_below (zero : ∀ n, P n 0)
    (down : ∀ {n m k}, P n m → k ≤ m → P n k)
    (hr : ENNReal.ofReal r < asymptoticRateOf P) :
    ∀ᶠ n : ℕ in atTop, P n ⌊r*n⌋₊ := by
  rw [rate_eq_floor_of_down zero down,lt_sSup_iff] at hr
  obtain ⟨_,⟨v,⟨_,N,h⟩,rfl⟩,lt⟩ := hr
  have e : r ≤ v := le_of_not_ge (fun hv => lt.not_ge (ENNReal.ofReal_le_ofReal hv))
  exact eventually_atTop.2 ⟨N,fun n hn => down (h n hn)
    (Nat.floor_mono (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg n)))⟩

theorem multiples_of_floor (hn : 0 < n)
    (h : ∀ᶠ j : ℕ in atTop, P j ⌊((m:ℝ)/n)*j⌋₊) :
    ∀ᶠ k : ℕ in atTop, P (k*n) (k*m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N,fun k hk => ?_⟩
  have a := hN (k*n) (hk.trans (Nat.le_mul_of_pos_right _ hn))
  have t : (m:ℝ)/n * ↑(k*n : ℕ) = ↑(k*m : ℕ) := by
    push_cast
    field_simp
  rw [t,Nat.floor_natCast] at a
  exact a

theorem stochastic_stable (X Y : Table T) : BlockStable (stochastic X.row Y.row) := by
  rw [← stochastic_eq]
  exact plain_stable _ _ (fun i => (diagonal_state _ (X.nonneg i) (X.norm i)).2)
    (fun i => (diagonal_state _ (Y.nonneg i) (Y.norm i)).2)

theorem ordinary_floor (hr : ENNReal.ofReal r < asymptoticRateOf (stochastic X.row Y.row)) :
    ∀ᶠ n : ℕ in atTop, stochastic X.row Y.row n ⌊r*n⌋₊ :=
  floor_below (stochastic_stable X Y).empty (stochastic_stable X Y).down hr

theorem ordinary_multiples (hn : 0 < n)
    (hr : ENNReal.ofReal ((m:ℝ)/n) < asymptoticRateOf (stochastic X.row Y.row)) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) :=
  multiples_of_floor hn (ordinary_floor hr)

variable [Fintype T]

theorem table_multiples (hx : shared X) (hn : 0 < n)
    (hr : ENNReal.ofReal ((m:ℝ)/n) < testRate X Y) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) := by
  apply ordinary_multiples hn
  rwa [rate_eq_blocks (stochastic_stable X Y),words_rate,table_rate hx]


theorem uniform_multiples (hx : shared X) (hy : Y ∈ domain X)
    (comp : Comparison X Y) (hn : 0 < n) (hm : 0 < m) {b : ℝ}
    (gap : m*b < n) (bound : ∀ a ∈ readings X Y, a ≤ b) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) := by
  apply table_multiples hx hn
  have e : ENNReal.ofReal ((m:ℝ)/n) = (ENNReal.ofReal ((n:ℝ)/m))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),inv_div]
  rw [(comparison_iff hx).mp comp,rowRate,ite_eq_left hy,e,ENNReal.inv_lt_inv]
  refine lt_of_le_of_lt (b := ENNReal.ofReal b) (sSup_le ?_)
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
  · rintro _ ⟨a,ha,rfl⟩
    exact ENNReal.ofReal_le_ofReal (bound _ ha)
  rw [lt_div_iff₀ (by positivity),mul_comm]
  exact gap

theorem strict_multiples (hx : shared X) (hy : Y ∈ domain X)
    (comp : Comparison X Y)
    (maximum : ¬ constant Y → ∃ b : ℝ, IsGreatest (readings X Y) b)
    (hn : 0 < n) (hm : 0 < m)
    (gap : ∀ g, basic X g → 0 < g X → m * g Y < n * g X) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) := by
  by_cases hc : constant Y
  · apply table_multiples hx hn
    rw [equal_output hx hy hc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨b,⟨_,g,hg,hp,rfl⟩,bound⟩ := maximum hc
  refine uniform_multiples hx hy comp hn hm ?_ (fun _ ha => bound ha)
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  exact gap _ hg hp

theorem strict_comparison_tail (hx : shared X) (hy : Y ∈ domain X)
    (comp : StrictComparison X Y)
    (maximum : ¬ constant Y → ∃ b : ℝ, IsGreatest (readings X Y) b)
    (hn : 0 < n) (hm : 0 < m)
    (gap : ∀ g, basic X g → 0 < g X → m * g Y < n * g X) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) :=
  strict_multiples hx hy (comparison_of_strict comp) maximum hn hm gap

end RowTail

#print axioms RowTail.floor_below
#print axioms RowTail.ordinary_floor
#print axioms RowTail.ordinary_multiples
#print axioms RowTail.table_multiples
#print axioms RowTail.uniform_multiples
#print axioms RowTail.strict_multiples
#print axioms RowTail.strict_comparison_tail
