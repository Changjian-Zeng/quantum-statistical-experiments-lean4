import ReserveGroups

/-! A common protocol for two short preparations gives a strict gain for
a row-dependent mixture, with no assumptions on ranks or distinctness. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker
set_option maxHeartbeats 900000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Y B : ι → Sq I} {t : ℕ} {a x y : ℝ}

private theorem reserve_full (hy : ∀ i, IsQuantumState (Y i))
    (hb : ∀ i, IsQuantumState (B i)) (ht : 0 < t) (p : plainBlocks Y B t (2*t)) :
    ReserveEmission Y B t t (fun i => tensorPowerMat (B i) (t+1)) := by
  apply ReserveEmission.of_full hy hb
  rw [show 2*t = t+1+(t-1) by omega] at p
  refine ((RowEmission.of_exact p).rearrange (splitWord I (t+1) (t-1)).symm).congr
    fun i => ?_
  rw [tensor_split]
  ext u v : 1
  simp only [submatrix_apply,Equiv.apply_symm_apply]

private theorem reserve_interpolate {W T : ι → Sq J}
    (p : ReserveEmission Y B t t (fun i => W i - T i))
    (q : ReserveEmission Y B t t (fun i => W i - T i + x • T i))
    (hx : 0 < x) (h : y ∈ Set.Icc (0:ℝ) x) :
    ReserveEmission.group Y B t W T 0 y := by
  have h1 := div_nonneg h.1 hx.le
  have h2 := sub_nonneg.mpr ((div_le_one hx).mpr h.2)
  apply ReserveEmission.first
  refine ((p.scale h2).add (q.scale h1)).congr fun i => ?_
  rw [smul_add,smul_smul,div_mul_cancel₀ _ hx.ne',← add_assoc,← add_smul,
    sub_add_cancel,one_smul,sub_smul,one_smul]
  abel

/-- With k+1 groups, a coefficient of at least 1/(k+1) is sufficient. -/
theorem reserve_growth_at (hy : ∀ i, IsQuantumState (Y i)) (hb : ∀ i, IsQuantumState (B i))
    (ht : 0 < t) (ha : a ∈ Set.Ioo (0:ℝ) 1) (p : plainBlocks Y B t (2*t))
    (hx : 0 < x) (q : RowEmission Y t (reserveSeed Y B t a x))
    (k : ℕ) (hk : 1/((k:ℝ)+1) ≤ x) :
    plainBlocks Y (fun i => (1-a) • Y i + a • B i) (k*(t+1)+t) ((k+1)*(t+1)) := by
  let V i := (1-a) • Y i + a • B i
  let W i := tensorPowerMat (V i) (t+1)
  let D i := a^(t+1) • tensorPowerMat (B i) (t+1)
  let T i := W i - D i
  have pp : plainBlocks Y B t t := exact_trans p
    (discard_power B (fun i => (hb i).2) (show t ≤ 2*t by omega))
  have u : ReserveStep Y B t (t+1) T := by
    refine (ReserveStep.tail ht ha pp t).congr fun i => ?_
    rw [RowEmission.power_scale]
  have d : ReserveStep Y B t (t+1) (fun i => W i - T i) := by
    refine (((ReserveStep.replacement ht pp).power t).scale (pow_nonneg ha.1.le (t+1))).congr
      fun i => ?_
    exact (sub_sub_cancel (W i) (D i)).symm
  have g : ReserveEmission Y B t t (fun i => W i - T i) := by
    refine ((reserve_full hy hb ht p).scale (pow_nonneg ha.1.le (t+1))).congr fun i => ?_
    exact (sub_sub_cancel (W i) (D i)).symm
  have v : ReserveEmission Y B t t (fun i => W i - T i + x • T i) := by
    have b : ReserveEmission Y B t t (fun i => D i + x • T i) :=
      ReserveEmission.of_full hy hb q
    refine b.congr fun i => ?_
    rw [show W i - T i = D i from sub_sub_cancel _ _]
  have g0 := reserve_interpolate g v hx (show (0:ℝ) ∈ Set.Icc 0 x from ⟨le_rfl,hx.le⟩)
  have g1 := reserve_interpolate g v hx
    (show 1/((k:ℝ)+1) ∈ Set.Icc (0:ℝ) x from ⟨by positivity,hk⟩)
  have h := (ReserveEmission.groups u d g1 g0 k).1
  unfold ReserveEmission.group at h
  rw [mul_one_div,div_self (by positivity : (k:ℝ)+1 ≠ 0),sub_self] at h
  simp only [zero_smul,sub_zero] at h
  have hv (i : ι) : IsQuantumState (V i) := by
    have e := mixture_state (hy i) (hb i)
      (show 1-a ∈ Set.Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩)
    rwa [sub_sub_cancel] at e
  apply RowEmission.finish hy hv
  refine ((h.release ht).rearrange (flatWord I (k+1) (t+1))).congr fun i => ?_
  exact (tensor_flatten (V i) (k+1) (t+1)).symm

theorem reserve_growth (hy : ∀ i, IsQuantumState (Y i)) (hb : ∀ i, IsQuantumState (B i))
    (ht : 0 < t) (ha : a ∈ Set.Ioo (0:ℝ) 1) (p : plainBlocks Y B t (2*t))
    (hx : 0 < x) (q : RowEmission Y t (reserveSeed Y B t a x)) :
    ∃ n : ℕ, 0 < n ∧ plainBlocks Y (fun i => (1-a) • Y i + a • B i) n (n+1) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/x)
  have h : 1/x ≤ (k:ℝ)+1 := hk.le.trans (le_add_of_nonneg_right zero_le_one)
  have v : 1/((k:ℝ)+1) ≤ x := (div_le_iff₀ (by positivity)).mpr
    (((div_le_iff₀ hx).mp h).trans_eq (mul_comm _ _))
  refine ⟨k*(t+1)+t,Nat.add_pos_right _ ht,?_⟩
  rw [show k*(t+1)+t+1 = (k+1)*(t+1) by ring]
  exact reserve_growth_at hy hb ht ha p hx q k v

end QuantumCommon
