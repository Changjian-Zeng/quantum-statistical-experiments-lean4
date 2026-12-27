import OrbitConversion

/-! A repair of k output copies from k nearby copies and t additional
inputs turns an anchored neighborhood rate into an ordinary lower bound. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped Kronecker ENNReal

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y Z U : ι → Sq J} {j : ι} {k t : ℕ} {r : ℝ}

theorem layer_slope_block (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) {n m : ℕ} (p : plainBlocks X Z n m)
    (g : Exact (fun i => tensorPowerMat (Z i) k ⊗ₖ tensorPowerMat (X i) t)
      (fun i => tensorPowerMat (U i) k)) :
    plainBlocks X U (n*k+m*t) (m*k) := by
  have b := repeat_block (plain_stable X Z (fun i => (hx i).2) (fun i => (hz i).2)) p k
  exact exact_trans (keep_suffix b) (repair_many g m)

variable [Fintype ι]

theorem anchor_slope_frequently (hx : ∀ i, IsQuantumState (X i))
    (h : ENNReal.ofReal r < anchorRate X Y j) :
    ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧
      ∃ z ∈ blockSlopes (plainBlocks X Z), r < z := by
  apply (trace_neighborhood Y _).mpr
  intro δ hδ
  obtain ⟨Z,v⟩ := lt_iSup_iff.mp (h.trans_le (iInf_le _ (⟨δ,hδ⟩ : Set.Ioi (0:ℝ))))
  have hz := Z.2.1.1
  rw [rate_eq_blocks (plain_stable X Z.val (fun i => (hx i).2) (fun i => (hz i).2)),
    lt_sSup_iff] at v
  obtain ⟨_,⟨z,p,rfl⟩,q⟩ := v
  exact ⟨Z.val,⟨hz,Z.2.1.2,z,p,lt_of_not_ge fun t => q.not_ge (ENNReal.ofReal_le_ofReal t)⟩,
    Z.2.2⟩

theorem layer_slope_of_frequently (hx : ∀ i, IsQuantumState (X i))
    (hu : ∀ i, IsQuantumState (U i)) (hk : 0 < k) (hr : 0 < r)
    (hp : ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧
      ∃ z ∈ blockSlopes (plainBlocks X Z), r < z)
    (g : ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq J, (∀ i, IsQuantumState (Z i)) → Z j = Y j →
      (∀ i, halfTrace (Z i - Y i) < δ) →
      (∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m) →
      Exact (fun i => tensorPowerMat (Z i) k ⊗ₖ tensorPowerMat (X i) t)
        (fun i => tensorPowerMat (U i) k)) :
    ENNReal.ofReal (r*k / ((k:ℝ) + t*r)) ≤ asymptoticRateOf (plainBlocks X U) := by
  obtain ⟨δ,hδ,f⟩ := g
  obtain ⟨Z,⟨hz,hj,_,⟨n,m,hn,p,rfl⟩,v⟩,d⟩ := (trace_neighborhood Y _).mp hp δ hδ
  have h := (lt_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp v
  have hm : 0 < m := Nat.cast_pos.mp ((mul_pos hr (Nat.cast_pos.mpr hn)).trans h)
  have block := layer_slope_block hx hz p (f Z hz hj d ⟨n,m,hn,hm,p⟩)
  have pos : 0 < n*k+m*t := Nat.add_pos_left (Nat.mul_pos hn hk) _
  rw [rate_eq_blocks (plain_stable X U (fun i => (hx i).2) (fun i => (hu i).2))]
  refine le_trans (b := ENNReal.ofReal (↑(m*k:ℕ) / ↑(n*k+m*t:ℕ))) ?_
    (le_sSup ⟨_,⟨_,_,pos,block,rfl⟩,rfl⟩)
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr pos : (0:ℝ) < _)).mpr
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.le (sq_nonneg (k:ℝ))]

theorem layer_slope_bound (hx : ∀ i, IsQuantumState (X i))
    (hu : ∀ i, IsQuantumState (U i)) (hk : 0 < k) (hr : 0 < r)
    (h : ENNReal.ofReal r < anchorRate X Y j)
    (g : ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq J, (∀ i, IsQuantumState (Z i)) → Z j = Y j →
      (∀ i, halfTrace (Z i - Y i) < δ) →
      (∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m) →
      Exact (fun i => tensorPowerMat (Z i) k ⊗ₖ tensorPowerMat (X i) t)
        (fun i => tensorPowerMat (U i) k)) :
    ENNReal.ofReal (r*k / ((k:ℝ) + t*r)) ≤ asymptoticRateOf (plainBlocks X U) :=
  layer_slope_of_frequently hx hu hk hr (anchor_slope_frequently hx h) g

end QuantumCommon
