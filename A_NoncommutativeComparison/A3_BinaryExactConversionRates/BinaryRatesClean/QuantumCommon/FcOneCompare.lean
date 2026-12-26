import QuantumCommon.FcOneExtra

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real Set Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

/-- The same comparison in product-word and nested block coordinates. -/
theorem fcSample_flatten (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G)
    (J : Finset (Fin 2)) (n m k : ℕ) (t : ℝ) :
    FcAt (fcBlock X (k*n)) (fcBlock Y (k*m)) J t ↔
      FcAt (fcBlock (fcBlock X n) k) (fcBlock (fcBlock Y m) k) J t := by
  unfold fcBlock
  simp only [tensor_flatten _ k n, tensor_flatten _ k m]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,?_⟩
    have he := fcFits_relabel h (flatWord I k n).symm (flatWord G k m).symm
    simpa [submatrix_submatrix] using he
  · rintro ⟨ht,h⟩
    exact ⟨ht,fcFits_relabel h _ _⟩

theorem fcSample_ray_cost (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G)
    (J : Finset (Fin 2)) (n m k : ℕ) :
    fcCost (fcBlock X (k*n)) (fcBlock Y (k*m)) J =
    fcBlockCost (fcBlock X n) (fcBlock Y m) J k := by
  unfold fcBlockCost fcCost
  exact congrArg sInf (Set.ext (fcSample_flatten X Y J n m k))

/-- The rounding error vanishes after division by the number of repetitions. -/
theorem fcExtra_compare (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : FcSampleBounds X J) (h : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      fcLimit (fcBlock X n) (fcBlock Y m) J / b ≤ fcExtraLimit X Y n m ∧
      fcExtraLimit X Y n m ≤ fcLimit (fcBlock X n) (fcBlock Y m) J / a := by
  have g := fcExtra_feasible hy hs h
  have hd := (fcLimit_spec (fcBlock_state hx n) (fcBlock_state hy m) h).1
  have hj := (fcExtra_spec hx hy g).1
  obtain ⟨a,b,ha,hb,hh⟩ := hs
  let D := fcBlockCost (fcBlock X n) (fcBlock Y m) J
  have hm (k : ℕ) : D k / b ≤ fcExtra X Y n m k ∧
      (fcExtra X Y n m k : ℝ) ≤ D k / a + 1 := by
    obtain ⟨t,ht⟩ := fcBlock_finite (fcBlock_state hx n) (fcBlock_state hy m) h k
    have he := (fcSample_flatten X Y J n m k t).mpr ht
    obtain ⟨l,hl,hlb,hla⟩ := (hh Y hy (k*n) (k*m)).mp ⟨t,he⟩
    rw [fcSample_ray_cost] at hlb hla
    rw [← hl.unique (fcExtra_min hx hy g k)]
    exact ⟨hlb,(Nat.cast_le.mpr hla).trans
      (Nat.ceil_lt_add_one (div_nonneg (fcCost_nonneg ⟨t,ht⟩) ha.le)).le⟩
  refine ⟨a,b,ha,hb,?_,?_⟩
  · apply le_of_tendsto_of_tendsto' (hd.div_const b) hj
    intro k
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (hm k).1 (Nat.cast_nonneg _)
  · have ht := (hd.div_const a).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at ht
    apply le_of_tendsto_of_tendsto' hj ht
    intro k
    rw [div_right_comm _ (k:ℝ), ← add_div]
    exact div_le_div_of_nonneg_right (hm k).2 (Nat.cast_nonneg _)

theorem fcExtra_zero_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : FcSampleBounds X J) (h : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t) :
    fcExtraLimit X Y n m = 0 ↔ fcLimit (fcBlock X n) (fcBlock Y m) J = 0 := by
  obtain ⟨a,b,ha,hb,hl,hu⟩ := fcExtra_compare hx hy hs h
  have hn := (fcLimit_spec (fcBlock_state hx n) (fcBlock_state hy m) h).2.1
  have hj := (fcExtra_spec hx hy (fcExtra_feasible hy hs h)).2.1
  constructor
  · intro he
    rw [he,div_le_iff₀ hb,zero_mul] at hl
    exact le_antisymm hl hn
  · intro he
    rw [he,zero_div] at hu
    exact le_antisymm hu hj

theorem fcExtra_sublinear_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : FcSampleBounds X J) (h : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t) :
    Tendsto (fun k : ℕ => (fcExtra X Y n m k : ℝ) / k) atTop (𝓝 0) ↔
      fcLimit (fcBlock X n) (fcBlock Y m) J = 0 := by
  rw [← fcExtra_zero_iff hx hy hs h]
  have ht := (fcExtra_spec hx hy (fcExtra_feasible hy hs h)).1
  exact ⟨fun hz => tendsto_nhds_unique ht hz, fun he => he ▸ ht⟩

end QuantumCommon
