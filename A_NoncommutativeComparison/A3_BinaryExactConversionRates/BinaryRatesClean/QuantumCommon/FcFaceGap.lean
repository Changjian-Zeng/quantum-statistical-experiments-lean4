import QuantumCommon.FcFaceGeo

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {w L t ε s c d : ℝ}

variable {ρ : ℚ}

theorem fcFace_every (u : WinFace X) (v : WinFace Y)
    (hu : log (altMaximum u / altMinimum v) ≤ t)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) :
    AltLevel u v (exp t) 0 C := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  have hr := div_pos (altMaximum_pos u) (altMinimum_pos v)
  refine altLevel_mono hr ((log_le_iff_le_exp hr).mp hu) ⟨hC, fun s => ?_⟩
  simpa only [altLine,div_mul_cancel₀ _ (altMinimum_pos v).ne',sub_self,zero_smul]
    using altScale_gap u v Ψ hr s.val

/-- Every feasible matrix transfers, even when the grid scale is
    outside the spectral bounds for the optimal scale. -/
theorem fcFace_geo_all (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hp : 0 < (ρ:ℝ)) (hu : (ρ:ℝ) < 1)
    (hl : -log (altMinimum u) - log (altMinimum v) ≤ L)
    (hw : (1-(ρ:ℝ))*L ≤ ε)
    {C : Sq (u.W × v.W)} (h : WinSDP u v (exp t) (fcFaceGeoNet ρ L ε) C) :
    AltLevel u v (exp (t+ε)) 0 C := by
  obtain ⟨i⟩ := u.nh
  obtain ⟨j⟩ := v.nh
  have h₁ := fcFace_bounds hx u i
  have h₂ := fcFace_bounds hy v j
  have hL : 0 ≤ L := by linarith
  have he := (mul_nonneg (sub_nonneg.mpr hu.le) hL).trans hw
  rcases le_or_gt (log (altMaximum u / altMinimum v)) t with hh | hh
  · exact fcFace_every u v (hh.trans (le_add_of_nonneg_right he))
      ⟨h.1,h.2.1,h.2.2.1,by simp⟩
  have ha := ConsumerAlt.requiredScale (hx 0).1 (hy 0).1 u v
    (fcFaceNet_nonempty ρ _) (fcFaceNet_good hp hu _) (exp_pos t) h
  have hb := (log_le_iff_le_exp (div_pos (altMinimum_pos u) (altMaximum_pos v))).mpr ha
  have hL' : 0 < L := by
    rw [log_div (altMaximum_pos u).ne' (altMinimum_pos v).ne'] at hh
    rw [log_div (altMinimum_pos u).ne' (altMaximum_pos v).ne'] at hb
    linarith [log_nonpos (altMaximum_pos u).le (altMaximum_le_one hx u),
      log_nonpos (altMaximum_pos v).le (altMaximum_le_one hy v)]
  exact fcFace_geo_extend hx (hy 0).1 u v hp hu hL
    ((mul_pos (sub_pos.mpr hu) hL').trans_le hw) hw (fcFace_fits hx hy u v hl hb hh.le) h

/-- The two signed thresholds are attained. Every optimal grid matrix
    is feasible for the full interval after increasing the log scale
    by the indicated amount. -/
def FcFaceGap (u : WinFace X) (v : WinFace Y) (T : Finset ℚ) (ε : ℝ) : Prop :=
  ∃ m g : ℝ, 0 ≤ m - g ∧ m - g ≤ ε ∧
    (∀ t : ℝ, (∃ C, AltLevel u v (exp t) 0 C) ↔ m ≤ t) ∧
    (∀ t : ℝ, (∃ C, WinSDP u v (exp t) T C) ↔ g ≤ t) ∧
    ∀ (t : ℝ) (C : Sq (u.W × v.W)), WinSDP u v (exp t) T C →
      AltLevel u v (exp (t+ε)) 0 C

theorem fcFace_geo_gap (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hp : 0 < (ρ:ℝ)) (hu : (ρ:ℝ) < 1)
    (hl : -log (altMinimum u) - log (altMinimum v) ≤ L)
    (hw : (1-(ρ:ℝ))*L ≤ ε) :
    FcFaceGap u v (fcFaceGeoNet ρ L ε) ε := by
  let T := fcFaceGeoNet ρ L ε
  have hT : ∀ q ∈ T, WinLabel q := fcFaceNet_good hp hu _
  have ht : T.Nonempty := fcFaceNet_nonempty _ _
  obtain ⟨a,C,_,ha,_,_,_,_,h,_⟩ := fcFace_critical hx hy u v
  obtain ⟨g,D,_,_,_,hg⟩ := ConsumerAlt.signedOptimum hx hy u v ht hT
  have hm (t : ℝ) : (∃ C, AltLevel u v (exp t) 0 C) ↔ log a ≤ t :=
    (h _ (exp_pos t)).2.1.trans (log_le_iff_le_exp ha).symm
  have hg' (t : ℝ) : (∃ C, WinSDP u v (exp t) T C) ↔ g ≤ t := by
    simpa only [ConsumerAlt.shift,zero_add,sub_zero] using (hg 0 t).2
  have he (t : ℝ) (C : Sq (u.W × v.W)) (hC : WinSDP u v (exp t) T C) :=
    fcFace_geo_all hx hy u v hp hu hl hw hC
  refine ⟨log a,g,?_,?_,hm,hg',he⟩
  · obtain ⟨B,hB⟩ := (hm _).mpr le_rfl
    exact sub_nonneg.mpr ((hg' _).mp
      ⟨B,fcFace_restrict (hx 0).1 (hy 0).1 u v hT (exp_pos _) hB⟩)
  · obtain ⟨B,hB⟩ := (hg' _).mpr le_rfl
    exact sub_le_iff_le_add'.mpr ((hm _).mp ⟨B,he _ _ hB⟩)

end QuantumCommon
