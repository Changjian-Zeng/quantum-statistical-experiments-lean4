import MatrixAlternatives

/-! Signed comparison at fixed labels. -/
noncomputable section
open Matrix QuantumCommon BlockDiagMemory QCert Filter
open scoped ComplexOrder Kronecker Topology
namespace ConsumerAlt
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

open Real

/-- Rescale every weak source moment without changing the equality rows. -/
def ShiftTest (u : WinFace X) (v : WinFace Y) (b t : ℝ) (T : Finset ℚ)
    (C : Sq (u.W × v.W)) : Prop :=
  C ∈ altDomain u v ∧ ∀ q ∈ T, let s := (q:ℝ);
    (s⁻¹ • (exp (b*s) • (u.columnᴴ * mpow (X 0) (-s) * u.column) -
      exp (-t*s) • winDual C (v.columnᴴ * mpow (Y 0) (-s) * v.column))).PosSemidef

omit [Fintype I] [DecidableEq I] in
theorem shiftLine (s b t : ℝ) (F B : Sq I) :
    (s⁻¹ • (exp (b*s) • F - exp (-t*s) • B)).PosSemidef ↔
    (s⁻¹ • (F - ((exp (b+t))^(-s)) • B)).PosSemidef := by
  have he : exp (b*s) * (exp (b+t))^(-s) = exp (-t*s) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have eq : s⁻¹ • (exp (b*s) • F - exp (-t*s) • B) =
      exp (b*s) • (s⁻¹ • (F - ((exp (b+t))^(-s)) • B)) := by
    rw [smul_comm (exp (b*s)) s⁻¹, smul_sub (exp (b*s)), smul_smul (exp (b*s)), he]
  rw [eq]
  constructor
  · intro h
    simpa only [inv_smul_smul₀ (exp_pos (b*s)).ne'] using
      h.smul (inv_nonneg.mpr (exp_pos (b*s)).le)
  · exact fun h => h.smul (exp_pos _).le

theorem shift (u : WinFace X) (v : WinFace Y) (b t : ℝ) (T : Finset ℚ)
    (C : Sq (u.W × v.W)) :
    ShiftTest u v b t T C ↔ WinSDP u v (exp (b+t)) T C := by
  rw [ShiftTest, altDomain_iff u v C 1]
  constructor
  · rintro ⟨h,hq⟩
    exact ⟨h.1,h.2.1,h.2.2.1,fun q hq' => (shiftLine q b t _ _).mp (hq q hq')⟩
  · intro h
    exact ⟨⟨h.1,h.2.1,h.2.2.1,by simp⟩,fun q hq => (shiftLine q b t _ _).mpr
      (h.2.2.2 q hq)⟩

theorem shiftedOptimum (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hT : ∀ q ∈ T, WinLabel q)
    (b : ℝ) (hb : 0 ≤ b) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∃ C, ShiftTest u v b t T C}
      (max 0 (log (altCut u v T) - b)) := by
  obtain ⟨hl,_,h⟩ := altCut_spec hx hy u v hT
  have iff' (t : ℝ) (ht : 0 ≤ t) : (∃ C, ShiftTest u v b t T C) ↔
      log (altCut u v T) ≤ b + t := by
    simp only [shift]
    rw [(h _ (one_le_exp_iff.mpr (add_nonneg hb ht))).2, log_le_iff_le_exp (by linarith)]
  refine ⟨⟨le_max_left _ _,(iff' _ (le_max_left _ _)).mpr ?_⟩,?_⟩
  · linarith [le_max_right (0:ℝ) (log (altCut u v T) - b)]
  · rintro t ⟨ht,hc⟩
    exact max_le ht (sub_le_iff_le_add'.mpr ((iff' t ht).mp hc))

theorem signedTranslate (u : WinFace X) (v : WinFace Y) (T : Finset ℚ) {m : ℝ}
    (hm : IsLeast {t : ℝ | ∃ C, WinSDP u v (exp t) T C} m) (b : ℝ) :
    IsLeast {t : ℝ | ∃ C, ShiftTest u v b t T C} (m-b) := by
  constructor
  · obtain ⟨C,hC⟩ := hm.1
    exact ⟨C,(shift u v b (m-b) T C).mpr (by rwa [show b + (m-b) = m by ring])⟩
  · rintro t ⟨C,hC⟩
    exact sub_le_iff_le_add'.mpr (hm.2 (show b+t ∈ {z : ℝ | ∃ D,
      WinSDP u v (exp z) T D} from ⟨C,(shift u v b t T C).mp hC⟩))

theorem positivePart (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hT : ∀ q ∈ T, WinLabel q) {m : ℝ}
    (hm : ∀ t : ℝ, (∃ C, WinSDP u v (exp t) T C) ↔ m ≤ t) :
    log (altCut u v T) = max 0 m := by
  obtain ⟨hl,_,h⟩ := altCut_spec hx hy u v hT
  apply le_antisymm
  · rw [log_le_iff_le_exp (by linarith)]
    exact (h _ (one_le_exp_iff.mpr (le_max_left 0 m))).2.mp
      ((hm _).mpr (le_max_right 0 m))
  · refine max_le (log_nonneg hl) ((hm _).mp ?_)
    rw [exp_log (by linarith)]
    exact (h _ hl).2.mpr le_rfl

omit [DecidableEq G] in
theorem weakLower (v : WinFace Y) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (altCurve v c⁻¹ s - winSlope (c * altMaximum v)⁻¹ s • (1 : Sq v.W)).PosSemidef := by
  have h (i : v.H) : winSlope (c * altMaximum v)⁻¹ s ≤
      winSlope (c⁻¹ * (v.weakPos.1.eigenvalues i)⁻¹) s := by
    rw [← mul_inv]
    have hi := one_div_le_one_div_of_le (mul_pos hc (v.weakPos.eigenvalues_pos i))
      (mul_le_mul_of_nonneg_left (le_altMaximum v i) hc.le)
    simp only [one_div] at hi
    rcases hi.eq_or_lt with he | he
    · rw [he]
    exact (winSlope_strict (inv_pos.mpr (mul_pos hc (altMaximum_pos v))) he s).le
  have he := binEval_mono
    (binEffects_psd ((v.weakPos.1.eigenvectorUnitary : Sq v.H)ᴴ * v.J)) h
  simpa only [altCurve, binEval, ← Finset.smul_sum, winGram v.weakPos v.hj] using he

theorem requiredScale (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hne : T.Nonempty)
    (hT : ∀ q ∈ T, WinLabel q) {c : ℝ} (hc : 0 < c)
    {C : Sq (u.W × v.W)} (h : WinSDP u v c T C) :
    altMinimum u / altMaximum v ≤ c := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨Ψ,_,_,hΨ⟩ := winSDP_iff.mp h
  let s : ℝ := q
  let a := winSlope (altMinimum u)⁻¹ s
  let b := winSlope (c * altMaximum v)⁻¹ s
  have H : (altPath u v c s (choiOnPairs Ψ.toLinearMap)).PosSemidef := by
    rw [altPath_eq hx hy u v hc (hT q hq).2.2]
    exact hΨ q hq
  rw [altPath, winDual_eq] at H
  have Hu : (a • (1 : Sq u.W) - altCurve u 1 s).PosSemidef := by
    simpa [a] using altCurve_upper u zero_lt_one s
  have Hv := winRawMoments_dual Ψ (r := -1) (a := b) (M := altCurve v c⁻¹ s)
    (by simpa only [neg_one_smul, neg_sub] using weakLower v hc s)
  rw [neg_one_smul, neg_sub] at Hv
  have E : ((a-b) • (1 : Sq u.W)).PosSemidef := by
    rw [sub_smul]
    convert (Hu.add H).add Hv using 1
    abel
  obtain ⟨i⟩ := (inferInstance : Nonempty u.W)
  have hd := (Complex.nonneg_iff.mp (E.diag_nonneg (i := i))).1
  have hba : b ≤ a := by
    apply sub_nonneg.mp
    simpa using hd
  rw [div_le_iff₀ (altMaximum_pos v)]
  by_contra! he
  have he' := one_div_lt_one_div_of_lt (mul_pos hc (altMaximum_pos v)) he
  simp only [one_div] at he'
  exact hba.not_gt (winSlope_strict (inv_pos.mpr (altMinimum_pos u)) he' s)

open Set Topology

theorem sufficientScale (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hT : ∀ q ∈ T, WinLabel q) :
    ∃ C, WinSDP u v (altMaximum u / altMinimum v) T C := by
  obtain ⟨D,hD⟩ := altDomain_nonempty hx hy u v
  obtain ⟨Ψ,_,ha,_⟩ := winSDP_iff.mp hD
  have hp := div_pos (altMaximum_pos u) (altMinimum_pos v)
  refine ⟨_,winSDP_iff.mpr ⟨Ψ,rfl,ha,fun q hq => ?_⟩⟩
  unfold WinReads
  rw [← altPath_eq (hx 0).1 (hy 0).1 u v hp (hT q hq).2.2]
  simpa only [div_mul_cancel₀ _ (altMinimum_pos v).ne',sub_self,zero_smul,sub_zero]
    using altScale_gap u v Ψ hp q

/-- The signed grid optimum is attained. The same matrix achieves the
translated threshold for all signed translations, even below scale one. -/
theorem signedOptimum (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hne : T.Nonempty)
    (hT : ∀ q ∈ T, WinLabel q) :
    ∃ (m : ℝ) (C : Sq (u.W × v.W)),
      log (altMinimum u / altMaximum v) ≤ m ∧
      m ≤ log (altMaximum u / altMinimum v) ∧
      log (altCut u v T) = max 0 m ∧
      ∀ b t : ℝ, (ShiftTest u v b t T C ↔ m - b ≤ t) ∧
        ((∃ D, ShiftTest u v b t T D) ↔ m - b ≤ t) := by
  let S := {t : ℝ | ∃ C, WinSDP u v (exp t) T C}
  have hs : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro d hd
    have hh := (altFails_iff (hx 0).1 (hy 0).1 u v (exp d) T).mpr fun D h => hd ⟨D,h⟩
    filter_upwards [(continuous_exp.tendsto d).eventually
      (altFails_nearby u v (exp_pos d) hh)] with z hz
    rintro ⟨D,hD⟩
    exact (altFails_iff (hx 0).1 (hy 0).1 u v (exp z) T).mp hz D hD
  have hu : log (altMaximum u / altMinimum v) ∈ S := by
    change ∃ C, WinSDP u v _ T C
    rw [exp_log (div_pos (altMaximum_pos u) (altMinimum_pos v))]
    exact sufficientScale hx hy u v hT
  have hl : log (altMinimum u / altMaximum v) ∈ lowerBounds S := by
    rintro t ⟨D,hD⟩
    rw [log_le_iff_le_exp (div_pos (altMinimum_pos u) (altMaximum_pos v))]
    exact requiredScale (hx 0).1 (hy 0).1 u v hne hT (exp_pos t) hD
  have hm := hs.isLeast_csInf ⟨_,hu⟩ ⟨_,hl⟩
  obtain ⟨C,hC⟩ := hm.1
  have up (t : ℝ) (ht : sInf S ≤ t) : WinSDP u v (exp t) T C :=
    altGrid_raise (hx 0).1 (hy 0).1 (exp_pos _) (exp_le_exp.mpr ht) hT hC
  have hh (t : ℝ) : (∃ D, WinSDP u v (exp t) T D) ↔ sInf S ≤ t :=
    ⟨fun h => hm.2 h,fun h => ⟨C,up _ h⟩⟩
  refine ⟨_,C,hl hm.1,hm.2 hu,positivePart hx hy u v hT hh,fun b t => ?_⟩
  rw [sub_le_iff_le_add']
  simp only [shift]
  exact ⟨⟨fun h => (hh _).mp ⟨_,h⟩, up _⟩, hh _⟩

theorem signedBasis (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hne : T.Nonempty)
    (hT : ∀ q ∈ T, WinLabel q) :
    ∃ (S : Finset ℚ) (m : ℝ) (C : Sq (u.W × v.W)),
      S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W ∧
      log (altCut u v T) = max 0 m ∧
      ∀ b t : ℝ, (ShiftTest u v b t T C ↔ m - b ≤ t) ∧
        ((∃ D, ShiftTest u v b t T D) ↔ m - b ≤ t) ∧
        ((∃ D, ShiftTest u v b t S D) ↔ m - b ≤ t) := by
  classical
  let U := T.powerset.filter fun S => S.Nonempty ∧ S.card ≤ altDim u.W v.W
  have he (S : Finset ℚ) : S ∈ U ↔ S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W := by
    simp only [U,Finset.mem_filter,Finset.mem_powerset]
  obtain ⟨a,ha⟩ := hne
  have hn : U.Nonempty := ⟨{a},(he _).mpr ⟨Finset.singleton_subset_iff.mpr ha,
    Finset.singleton_nonempty _,by simp [altDim]⟩⟩
  have pick (P : U) : ∃ l : ℝ, ∀ t : ℝ, (∃ D, WinSDP u v (exp t) P.val D) ↔ l ≤ t := by
    obtain ⟨hpt,hp,_⟩ := (he _).mp P.property
    obtain ⟨l,_,_,_,_,h⟩ := signedOptimum hx hy u v hp (fun i hi => hT i (hpt hi))
    exact ⟨l,fun t => by simpa only [shift,zero_add,sub_zero] using (h 0 t).2⟩
  choose l hl using pick
  have : Nonempty U := hn.to_subtype
  obtain ⟨S,_,hm⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  obtain ⟨hst,hs,hc⟩ := (he _).mp S.property
  obtain ⟨m,C,_,_,hcut,h⟩ := signedOptimum hx hy u v ⟨a,ha⟩ hT
  have hfull (t : ℝ) : (∃ D, WinSDP u v (exp t) T D) ↔ m ≤ t := by
    simpa only [shift,zero_add,sub_zero] using (h 0 t).2
  have heq : l S = m := by
    apply le_antisymm
    · obtain ⟨D,hD⟩ := (hfull m).mpr le_rfl
      exact (hl S m).mp ⟨D,hD.1,hD.2.1,hD.2.2.1,fun z hz => hD.2.2.2 z (hst hz)⟩
    · obtain ⟨_,P,hpt,hp,hcard,hiff,_⟩ := altGrid_exact hx hy u v (exp (l S)) T ⟨a,ha⟩
      let Q : U := ⟨P,(he _).mpr ⟨hpt,hp,hcard⟩⟩
      exact (hfull _).mp (hiff.mpr ((hl Q _).mpr (hm Q (Finset.mem_univ Q))))
  refine ⟨S.val,m,C,hst,hs,hc,hcut,fun b t => ⟨(h b t).1,(h b t).2,?_⟩⟩
  simp only [shift,hl S,heq,sub_le_iff_le_add']

theorem reversePin :
    (∀ t : ℝ, (∃ C, WinSDP altPinTarget altPinSource (exp t) (winNetNat 2) C) ↔
      log (1/9) ≤ t) ∧
    log (1/9) < 0 ∧ log (altCut altPinTarget altPinSource (winNetNat 2)) = 0 := by
  have hr (t : ℝ) : (∃ C, WinSDP altPinTarget altPinSource (exp t) (winNetNat 2) C) ↔
      log (1/9) ≤ t := by
    unfold altPinSource altPinTarget
    rw [altPinFace_grid _ _ _ _ (exp_pos t) _ ⟨_,altPhase_half_mem,by norm_num⟩,
      log_le_iff_le_exp (by norm_num)]
    norm_num
  have hn : log (1/9) < 0 := log_neg (by norm_num) (by norm_num)
  refine ⟨hr,hn,?_⟩
  rw [positivePart (altPinPair_state (by norm_num) (by norm_num))
    (altPinPair_state (by norm_num) (by norm_num))
    _ _ (winNetNat_good (le_refl 2)) hr, max_eq_left hn.le]

/-- One basis and one primal matrix work at all translations. For each
strict margin the same rational data refute every instance below it. -/
theorem signedUniform (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hne : T.Nonempty)
    (hT : ∀ q ∈ T, WinLabel q) :
    ∃ (S : Finset ℚ) (m : ℝ) (C : Sq (u.W × v.W)),
      S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W ∧
      (∀ b t : ℝ, (ShiftTest u v b t T C ↔ m - b ≤ t) ∧
        ((∃ D, ShiftTest u v b t T D) ↔ m - b ≤ t)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, n ≤ altDim u.W v.W ∧
        ∃ (q : Fin n → S) (z : Fin n → u.W → ℚ × ℚ)
          (w : AltRow u.W v.W → ℚ) (r : ℚ), 0 < r ∧
          ∀ b t : ℝ, b + t ≤ m - ε →
          (altCheck u v (exp (b+t)) q z w - (r : ℝ) • (1 : Sq (u.W × v.W))).PosSemidef := by
  obtain ⟨S,m,C,hst,hs,hc,_,h⟩ := signedBasis hx hy u v hne hT
  refine ⟨S,m,C,hst,hs,hc,fun b t => ⟨(h b t).1,(h b t).2.1⟩,fun ε hε => ?_⟩
  have he : AltFails u v (exp (m-ε)) S := by
    rw [altFails_iff (hx 0).1 (hy 0).1,← not_exists]
    have hh := (h 0 (m-ε)).2.2
    simp only [shift,zero_add,sub_zero] at hh
    rw [hh]
    linarith
  obtain ⟨n,hn,q,z,w,hp⟩ := he
  obtain ⟨r,hr,hr'⟩ := altPosDef_rat_lower hp
  refine ⟨n,hn,q,z,w,r,hr,fun b t hbt => ?_⟩
  simpa only [sub_add_sub_cancel] using
    (altCheck_antitone u v (hy 0).1 (exp_pos _) (exp_le_exp.mpr hbt) q z w).add hr'

theorem emptyShift (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (b : ℝ) :
    ¬ ∃ m : ℝ, IsLeast {t : ℝ | ∃ C, ShiftTest u v b t ∅ C} m := by
  rintro ⟨m,hm⟩
  obtain ⟨C,hC⟩ := altDomain_nonempty hx hy u v
  have h : m ≤ m-1 := hm.2 (show m-1 ∈ {t : ℝ | ∃ D, ShiftTest u v b t ∅ D} from
    ⟨C,hC,by simp⟩)
  linarith

end ConsumerAlt
