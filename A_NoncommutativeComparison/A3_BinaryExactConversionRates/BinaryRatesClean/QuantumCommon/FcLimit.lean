import QuantumCommon.FcTensor

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

/-- Only use this real infimum under a finite feasibility premise. -/
def fcLimit (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (J : Finset (Fin 2)) :=
  sInf ((fun n : ℕ => fcBlockCost X Y J n / n) '' Ici 1)

theorem fcBlock_finite (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (n : ℕ) : ∃ t, FcAt (fcBlock X n) (fcBlock Y n) J t := by
  obtain ⟨t,ht⟩ := h
  exact ⟨_,fcAt_power hx hy ht n⟩

theorem fcBlock_subadditive (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) : Subadditive (fcBlockCost X Y J) := by
  intro n m
  exact (fcLeast (fcBlock_finite hx hy h (n+m))).2 (fcAt_add hx hy
    (fcLeast (fcBlock_finite hx hy h n)).1 (fcLeast (fcBlock_finite hx hy h m)).1)

theorem fcLimit_spec (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) :
    Tendsto (fun n : ℕ => fcBlockCost X Y J n / n) atTop (𝓝 (fcLimit X Y J)) ∧
    0 ≤ fcLimit X Y J ∧
    ∀ n : ℕ, 0 < n → fcLimit X Y J ≤ fcBlockCost X Y J n / n := by
  have hu := fcBlock_subadditive hx hy h
  have hl (n : ℕ) : 0 ≤ fcBlockCost X Y J n / n :=
    div_nonneg (fcCost_nonneg (fcBlock_finite hx hy h n)) (Nat.cast_nonneg _)
  have hb : BddBelow (Set.range fun n : ℕ => fcBlockCost X Y J n / n) := by
    exact ⟨0,by rintro _ ⟨n,rfl⟩; exact hl n⟩
  have he : hu.lim = fcLimit X Y J := by rw [Subadditive.lim,fcLimit]
  rw [← he]
  exact ⟨hu.tendsto_lim hb,ge_of_tendsto (hu.tendsto_lim hb) (Eventually.of_forall hl),
    fun _ hn => hu.lim_le_div hb hn.ne'⟩

theorem fcLimit_le (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (hn : 0 < n) (ht : FcAt (fcBlock X n) (fcBlock Y n) J t) :
    fcLimit X Y J ≤ t/n :=
  ((fcLimit_spec hx hy h).2.2 n hn).trans
    (div_le_div_of_nonneg_right ((fcLeast ⟨_,ht⟩).2 ht) (Nat.cast_nonneg _))

theorem fcLimit_above (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (hs : fcLimit X Y J < s) :
    ∀ᶠ n : ℕ in atTop, plainBlocks (fcRows X (fcMass J s)) Y n n := by
  obtain ⟨ht,hp,_⟩ := fcLimit_spec hx hy h
  filter_upwards [ht.eventually (gt_mem_nhds hs),eventually_gt_atTop 0] with n he hn
  apply (fcRows_power_iff hx (fcBlock_state hy n) (hp.trans hs.le) n).mpr
  rw [fcCost_iff (fcBlock_state hx n) (fcBlock_finite hx hy h n),mul_comm]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp he).le

theorem fcLimit_below (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (hp : 0 ≤ s) (hs : s < fcLimit X Y J) (hn : 0 < n) :
    ¬ plainBlocks (fcRows X (fcMass J s)) Y n n := by
  intro he
  have hl := fcLimit_le hx hy h hn ((fcRows_power_iff hx (fcBlock_state hy n) hp n).mp he)
  rw [mul_comm,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne'] at hl
  exact hs.not_ge hl

end QuantumCommon
