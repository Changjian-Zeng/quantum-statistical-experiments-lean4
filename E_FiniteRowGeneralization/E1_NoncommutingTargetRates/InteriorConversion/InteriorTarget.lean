import CommonRanges

/-! A faithful reset state allows tests of arbitrary targets, including
singular ones, by strict gains along a single line of mixtures. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {σ : Sq J} {b : ℝ}

def mixedRows (Y : ι → Sq J) (σ : Sq J) (b : ℝ) (i : ι) : Sq J :=
  b • Y i + (1-b) • σ

def WeakApprox (X : ι → Sq I) (Y : ι → Sq J) : Prop :=
  ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ FixedOverhead X Z

omit [Fintype J] [DecidableEq J] in
theorem mixedRows_limit (Y : ι → Sq J) (σ : Sq J) :
    Tendsto (mixedRows Y σ) (𝓝[<] 1) (𝓝 Y) := by
  have hc : Continuous (mixedRows Y σ) := by
    apply continuous_pi
    intro i
    unfold mixedRows
    fun_prop
  have e : mixedRows Y σ 1 = Y := by funext i; simp [mixedRows]
  simpa only [e] using (hc.continuousWithinAt (s := Set.Iio (1:ℝ)) (x := 1)).tendsto

omit [Fintype J] [DecidableEq J] in
theorem mixedRows_comp (Y : ι → Sq J) (σ : Sq J) (b t : ℝ) :
    mixedRows (mixedRows Y σ b) σ t = mixedRows Y σ (t*b) := by
  funext i
  unfold mixedRows
  rw [smul_add,smul_smul,smul_smul,add_assoc,← add_smul,show t*(1-b)+(1-t) = 1-t*b by ring]

omit [DecidableEq J] in
theorem mixedRows_faithful (hy : ∀ i, IsQuantumState (Y i)) (hσ : IsFaithfulState σ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (i : ι) : IsFaithfulState (mixedRows Y σ b i) := by
  refine ⟨?_,(mixture_state (hy i) hσ.isQuantumState hb).2⟩
  rw [mixedRows,add_comm]
  exact (hσ.1.smul (sub_pos.mpr hb.2)).add_posSemidef ((hy i).1.smul hb.1.le)

/-- One channel works simultaneously for all normalized input matrices. -/
theorem mixedRows_channel (hσ : IsQuantumState σ) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    ∃ Φ : CPTPMap J J, ∀ A : Sq J, IsQuantumState A → Φ.apply A = b • A + (1-b) • σ := by
  obtain ⟨T,t⟩ := constant_state_channel J σ hσ
  obtain ⟨Φ,p⟩ := RowEmission.combine (CPTPMap.id J) T hb.1.le
    (sub_nonneg.mpr hb.2.le) (add_sub_cancel _ _)
  refine ⟨Φ,fun A hA => ?_⟩
  rw [p,CPTPMap.id_apply,t,hA.2,one_smul]

theorem mixedRows_exact (hy : ∀ i, IsQuantumState (Y i)) (hσ : IsQuantumState σ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) : Exact Y (mixedRows Y σ b) := by
  obtain ⟨Φ,p⟩ := mixedRows_channel hσ hb
  exact ⟨Φ,fun i => p _ (hy i)⟩

theorem weak_approx_mix (h : WeakApprox X Y) (hσ : IsQuantumState σ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) : WeakApprox X (mixedRows Y σ b) := by
  have hc : Continuous (fun Z : ι → Sq J => mixedRows Z σ b) := by
    apply continuous_pi
    intro i
    unfold mixedRows
    fun_prop
  apply (hc.tendsto Y).frequently
  apply h.mono
  rintro Z ⟨hz,c,v⟩
  exact ⟨fun i => mixture_state (hz i) hσ hb,
    c,fun n => exact_trans (v n) (exact_power (mixedRows_exact hz hσ hb) n)⟩

/-- Pass first to a less noisy faithful target. A second reset then gives
strict gain at the desired mixture coefficient. -/
theorem weak_approx_iff_mix [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hσ : IsFaithfulState σ) :
    WeakApprox X Y ↔ ∀ b ∈ Set.Ioo (0:ℝ) 1, StrictGain X (mixedRows Y σ b) := by
  constructor
  · intro h b hb
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      obtain ⟨Φ,_⟩ := constant_state_channel (Fin 1 → I) _
        (tensorPowerMat_isQuantumState hσ.isQuantumState 2)
      exact ⟨1,2,one_pos,by decide,Φ,fun i => isEmptyElim i⟩
    | inr inhabited =>
      have : Nonempty J := by
        by_contra e
        let _ : IsEmpty J := not_nonempty_iff.mp e
        have z : σ = 0 := by ext i; exact isEmptyElim i
        exact zero_ne_one (by simpa only [z,trace_zero] using hσ.2 : (0:ℂ) = 1)
      obtain ⟨c,hbc,hc⟩ := exists_between hb.2
      have pc : c ∈ Set.Ioo (0:ℝ) 1 := ⟨hb.1.trans hbc,hc⟩
      have q := mixedRows_faithful hy hσ pc
      have p := threshold_near hx q (weak_approx_mix h hσ.isQuantumState pc)
      have ht : b/c ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hb.1 pc.1,(div_lt_one pc.1).mpr hbc⟩
      have v i := (q i).isQuantumState
      obtain ⟨n,hn,r⟩ := faithful_mixture_growth v hσ ht
      apply gain_compose hx v (fun i => (mixedRows_faithful hy hσ hb i).isQuantumState) p
      have g : StrictGain (mixedRows Y σ c) (mixedRows (mixedRows Y σ c) σ (b/c)) :=
        ⟨n,n+1,hn,Nat.lt_succ_self _,r⟩
      rwa [mixedRows_comp,div_mul_cancel₀ _ pc.1.ne'] at g
  · intro h
    apply (mixedRows_limit Y σ).frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with b hb
    obtain ⟨n,m,hn,hm,g⟩ := h b hb
    have hz i := (mixedRows_faithful hy hσ hb i).isQuantumState
    exact ⟨hz,overhead_of_equal hz (eventual_equal_of_gain hx hz hn hm g)⟩

end QuantumCommon
