import QuantumCommon.FcFaceNet

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {w L t ε s c d : ℝ}

variable {ρ : ℚ}

def fcFaceGeoNet (ρ : ℚ) (L ε : ℝ) : Finset ℚ :=
  fcFaceNet ρ (fcFaceDepth ρ (winPolyLength L (exp (ε/2))))

theorem fcFace_restrict (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) {T : Finset ℚ} (hT : ∀ q ∈ T, WinLabel q)
    (hc : 0 < c) {C : Sq (u.W × v.W)} (h : AltLevel u v c 0 C) :
    WinSDP u v c T C := by
  refine ⟨h.1.1,h.1.2.1,h.1.2.2.1,fun q hq => ?_⟩
  obtain ⟨hl,hu,hn⟩ := hT q hq
  have he := h.2 ⟨q,hl.le,hu.le⟩
  rw [zero_smul,sub_zero] at he
  change (altPath u v c q C).PosSemidef at he
  rw [altPath_rat hx hy hc h.1 hn] at he
  exact he

/-- The same Choi matrix extends from the geometric grid to the closed
    interval. The initial signed logarithmic scale may be negative. -/
theorem fcFace_geo_extend (hx : ∀ i, IsQuantumState (X i)) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hp : 0 < (ρ:ℝ)) (hu : (ρ:ℝ) < 1)
    (hl : 0 ≤ L) (he : 0 < ε) (hw : (1-(ρ:ℝ))*L ≤ ε) (hf : WinFits u v (exp t) L)
    {C : Sq (u.W × v.W)} (h : WinSDP u v (exp t) (fcFaceGeoNet ρ L ε) C) :
    AltLevel u v (exp (t+ε)) 0 C := by
  have hC : C ∈ altDomain u v := ⟨h.1,h.2.1,h.2.2.1,by simp⟩
  refine ⟨hC,fun s => ?_⟩
  rw [zero_smul,sub_zero]
  change (altPath u v (exp (t+ε)) s.val C).PosSemidef
  let r := exp (ε/2)
  let N := winPolyLength L r
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (half_pos he)
  obtain ⟨q,hq,hh⟩ := fcFaceNet_cover hp (fcFaceDepth ρ N) s
  have hq' : (altPath u v (exp t) q C).PosSemidef := by
    rw [altPath_rat (hx 0).1 hy (exp_pos t) hC (fcFaceNet_good hp hu _ q hq).2.2]
    exact h.2.2.2 q hq
  rcases hh with ⟨a,ha,ha',heq⟩ | ⟨hs,hδ⟩
  · rw [heq] at hq'
    refine fcFace_geo_step hx u v hC (hp.trans_le ha) ha' (L := L) ?_
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) hl).trans hw) hq'
    intro j
    have hv := (abs_le.mp (hf.2 j)).2
    rw [Real.log_mul (inv_pos.mpr (exp_pos t)).ne' (inv_pos.mpr (v.weakPos.eigenvalues_pos j)).ne',
      log_inv (exp t),log_exp] at hv
    linarith only [hv]
  · obtain ⟨_,hN,hB,hE⟩ := winSize_length hl hr
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from Nat.lt_of_lt_of_le (by decide) hN)
    have hb := hδ.trans (fcFaceDepth_le hp hu hn)
    have heq : exp (t+ε) = exp t * r * r := by
      unfold r
      rw [← exp_add,← exp_add]
      congr 1
      ring
    rw [heq]
    refine fcFace_near_step u v hC (exp_pos t) hr hf hs ?_ ?_ hq'
    · apply (mul_le_mul hB hb (abs_nonneg _) hn.le).trans
      exact (mul_inv_cancel₀ hn.ne').le
    · apply (mul_le_mul hE hb (abs_nonneg _) (mul_nonneg hn.le (log_pos hr).le)).trans
      rw [mul_comm (N:ℝ),mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]

theorem fcFace_bounds (hx : ∀ i, IsQuantumState (X i)) (u : WinFace X) (i : u.H) :
    0 ≤ log ((u.weakPos.1.eigenvalues i)⁻¹) ∧
    log ((u.weakPos.1.eigenvalues i)⁻¹) ≤ - log (altMinimum u) := by
  constructor
  · exact log_nonneg ((one_le_inv₀ (u.weakPos.eigenvalues_pos i)).mpr
      ((le_altMaximum u i).trans (altMaximum_le_one hx u)))
  rw [log_inv,neg_le_neg_iff]
  exact log_le_log (altMinimum_pos u) (altMinimum_le u i)

theorem fcFace_fits (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y)
    (hl : -log (altMinimum u) - log (altMinimum v) ≤ L)
    (ha : log (altMinimum u / altMaximum v) ≤ t)
    (hb : t ≤ log (altMaximum u / altMinimum v)) :
    WinFits u v (exp t) L := by
  rw [log_div (altMinimum_pos u).ne' (altMaximum_pos v).ne'] at ha
  rw [log_div (altMaximum_pos u).ne' (altMinimum_pos v).ne'] at hb
  have h₁ := log_nonpos (altMaximum_pos u).le (altMaximum_le_one hx u)
  have h₂ := log_nonpos (altMaximum_pos v).le (altMaximum_le_one hy v)
  obtain ⟨i⟩ := u.nh
  obtain ⟨j⟩ := v.nh
  have h₃ := fcFace_bounds hx u i
  have h₄ := fcFace_bounds hy v j
  constructor
  · intro k
    rw [abs_of_nonneg (fcFace_bounds hx u k).1]
    linarith [(fcFace_bounds hx u k).2]
  · intro k
    rw [Real.log_mul (inv_pos.mpr (exp_pos t)).ne' (inv_pos.mpr (v.weakPos.eigenvalues_pos k)).ne',
      log_inv (exp t),log_exp,abs_le]
    constructor <;> linarith [fcFace_bounds hy v k]

end QuantumCommon
