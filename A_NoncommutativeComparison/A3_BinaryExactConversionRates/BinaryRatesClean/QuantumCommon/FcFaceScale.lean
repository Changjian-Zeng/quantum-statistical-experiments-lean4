import QuantumCommon.FcFaceCritical

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {p q c : ℝ}

theorem fcFace_domain_two (u : WinFace X) (v : WinFace Y)
    (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1)
    (C : Sq (u.W × v.W)) :
    C ∈ altDomain (fcFace u hp ht) (fcFace v hq hs) ↔ C ∈ altDomain u v := by
  erw [fcFace_domain,fcFace_target_domain]
  rfl

theorem fcFace_psd_two (u : WinFace X) (v : WinFace Y)
    (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1)
    (hc : 0 < c) {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) (s : ℝ) :
    (altPath (fcFace u hp ht) (fcFace v hq hs) c s C).PosSemidef ↔
      (altPath u v (c * q / p) s C).PosSemidef := by
  erw [fcFace_path_two u v hp ht hq hs hc hC]
  change ((p ^ (-s)) • altPath u v (c * q / p) s C).PosSemidef ↔ _
  have h := Real.rpow_pos_of_pos hp (-s)
  constructor
  · intro he
    simpa only [inv_smul_smul₀ h.ne'] using he.smul (inv_nonneg.mpr h.le)
  · exact fun he => he.smul h.le

theorem fcFace_level_two (u : WinFace X) (v : WinFace Y)
    (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1)
    (hc : 0 < c) (C : Sq (u.W × v.W)) :
    AltLevel (fcFace u hp ht) (fcFace v hq hs) c 0 C ↔ AltLevel u v (c * q / p) 0 C := by
  simp only [AltLevel,altLine,zero_smul,sub_zero]
  erw [fcFace_domain_two u v hp ht hq hs C]
  exact and_congr_right fun h => forall_congr' fun s => fcFace_psd_two u v hp ht hq hs hc h s.val

theorem fcFace_part_two (u : WinFace X) (v : WinFace Y)
    (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1)
    (hc : 0 < c) (T : Finset AltInterval) (C : Sq (u.W × v.W)) :
    AltPart (fcFace u hp ht) (fcFace v hq hs) c T 0 C ↔ AltPart u v (c * q / p) T 0 C := by
  simp only [AltPart,altLine,zero_smul,sub_zero]
  erw [fcFace_domain_two u v hp ht hq hs C]
  exact and_congr_right fun h => forall_congr' fun s => forall_congr' fun _ =>
    fcFace_psd_two u v hp ht hq hs hc h s.val

theorem fcFace_translate {a : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    a ≤ exp t * q / p ↔ log a + log p - log q ≤ t := by
  rw [le_div_iff₀ hp,← div_le_iff₀ hq,← log_le_iff_le_exp (div_pos (mul_pos ha hp) hq),
    log_div (mul_pos ha hp).ne' hq.ne',log_mul ha.ne' hp.ne']

theorem fcFace_translate_eq {a : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) :
    exp (log a + log p - log q) * q / p = a := by
  rw [exp_sub,exp_add,exp_log ha,exp_log hp,exp_log hq,div_mul_cancel₀ _ hq.ne',
    mul_div_cancel_right₀ _ hp.ne']

/-- A signed threshold and a single witness valid simultaneously for
    every pair of retentions. The same set of real parameters detects
    failure, and its null directions persist at all translated optima. -/
theorem fcFace_signed_two (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ (m : ℝ) (C : Sq (u.W × v.W)) (T : Finset AltInterval),
      log (altMinimum u / altMaximum v) ≤ m ∧ m ≤ log (altMaximum u / altMinimum v) ∧
      T.Nonempty ∧ T.card ≤ altDim u.W v.W ∧
      (∀ {p q : ℝ} (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1) (t : ℝ),
        (AltLevel (fcFace u hp ht) (fcFace v hq hs) (exp t) 0 C ↔ m + log p - log q ≤ t) ∧
        ((∃ D, AltLevel (fcFace u hp ht) (fcFace v hq hs) (exp t) 0 D) ↔ m + log p - log q ≤ t) ∧
        ((∃ D, AltPart (fcFace u hp ht) (fcFace v hq hs) (exp t) T 0 D) ↔ m + log p - log q ≤ t)) ∧
      ∀ s ∈ T, ∃ x : AltSphere u.W, ∀ {p q : ℝ}
        (hp : 0 < p) (ht : p ≤ 1) (hq : 0 < q) (hs : q ≤ 1) (D : Sq (u.W × v.W)),
        AltPart (fcFace u hp ht) (fcFace v hq hs) (exp (m + log p - log q)) T 0 D →
        altLine (fcFace u hp ht) (fcFace v hq hs) (exp (m + log p - log q)) s D *ᵥ x.val = 0 := by
  obtain ⟨a,C,T,ha,hl,hu,hT,hn,h,he⟩ := fcFace_critical hx hy u v
  refine ⟨log a,C,T,log_le_log (div_pos (altMinimum_pos u) (altMaximum_pos v)) hl,
    log_le_log ha hu,hT,hn,?_,?_⟩
  · intro p q hp ht hq hs t
    obtain ⟨h₁,h₂,h₃⟩ := h _ (div_pos (mul_pos (exp_pos t) hq) hp)
    have ht' := fcFace_translate ha hp hq t
    refine ⟨(fcFace_level_two u v hp ht hq hs (exp_pos t) C).trans (h₁.trans ht'),?_,?_⟩
    · exact (exists_congr fun D => fcFace_level_two u v hp ht hq hs (exp_pos t) D).trans
        (h₂.trans ht')
    · exact (exists_congr fun D => fcFace_part_two u v hp ht hq hs (exp_pos t) T D).trans
        (h₃.trans ht')
  · intro s hst
    obtain ⟨x,hx'⟩ := he s hst
    refine ⟨x,?_⟩
    intro p q hp ht hq hs D hD
    have hd := (fcFace_part_two u v hp ht hq hs (exp_pos _) T D).mp hD
    rw [fcFace_translate_eq ha hp hq] at hd
    unfold altLine
    erw [fcFace_path_two u v hp ht hq hs (exp_pos _) hd.1,fcFace_translate_eq ha hp hq,
      Matrix.smul_mulVec,hx' D hd]
    change p ^ (-s.val) • (0 : u.W → ℂ) = 0
    rw [smul_zero]

end QuantumCommon
