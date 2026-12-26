import QuantumCommon.SingularPairBounds

/-! The negative log profile is supported from above at every order by the
affine function corresponding to a finite tilt. The chord estimates below
use no division, so both endpoint minimizers are allowed. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}

theorem profile_log_support (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : 0 < commonRoot A B) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ u v : ℝ, -log (commonProfile A B s) = s*u + v ∧
      ∀ r ∈ Set.Icc (0:ℝ) 1, -log (commonProfile A B r) ≤ r*u + v := by
  obtain ⟨u,hu⟩ := (profile_attained ha hb hs).1
  let w := commonRoot A (tiltRow B u)
  have hp : 0 < commonProfile A B s := h.trans_le ((profile_min ha hb).2 ⟨s,hs,rfl⟩)
  have heq : exp (-(s*u)) * w = commonProfile A B s := hu
  have hw : 0 < w := (mul_pos_iff_of_pos_left (exp_pos (-(s*u)))).mp (hp.trans_eq heq.symm)
  have he (r : ℝ) : -log (exp (-(r*u)) * w) = r*u + -log w := by
    rw [log_mul (exp_pos _).ne' hw.ne', log_exp]
    ring
  refine ⟨u,-log w,?_,?_⟩
  · rw [← hu]
    exact he s
  · intro r hr
    have ht : exp (-(r*u)) * w ≤ commonProfile A B r :=
      (profile_attained ha hb hr).2 ⟨u,rfl⟩
    exact (neg_le_neg (Real.log_le_log (mul_pos (exp_pos _) hw) ht)).trans_eq (he r)

theorem profile_neglog_nn (ha : IsQuantumState A) (hb : IsQuantumState B)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ -log (commonProfile A B s) :=
  neg_nonneg.mpr (Real.log_nonpos (profile_nn ha.1 hb.1 s hs) (profile_le_one ha hb hs))

theorem profile_chord (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : 0 < commonRoot A B) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : commonProfile A B t = commonRoot A B) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (t ≤ s → (1-s)*(-log (commonRoot A B)) ≤ (1-t)*(-log (commonProfile A B s))) ∧
    (s ≤ t → s*(-log (commonRoot A B)) ≤ t*(-log (commonProfile A B s))) := by
  obtain ⟨u,v,es,hu⟩ := profile_log_support ha.1 hb.1 h hs
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have a := (profile_neglog_nn ha hb h₀).trans (hu 0 h₀)
  have b := (profile_neglog_nn ha hb h₁).trans (hu 1 h₁)
  rw [← he, es]
  constructor
  · intro hts
    apply (mul_le_mul_of_nonneg_left (hu t ht) (sub_nonneg.mpr hs.2)).trans
    linarith only [mul_nonneg (sub_nonneg.mpr hts) b]
  · intro hst
    apply (mul_le_mul_of_nonneg_left (hu t ht) hs.1).trans
    linarith only [mul_nonneg (sub_nonneg.mpr hst) a]

theorem profile_peak (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : 0 < commonRoot A B) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : commonProfile A B t = commonRoot A B) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (t ≤ s → (1-s)*(-Real.log (commonRoot A B)) ≤ -Real.log (commonProfile A B s)) ∧
    (s ≤ t → s*(-Real.log (commonRoot A B)) ≤ -Real.log (commonProfile A B s)) := by
  have hu := profile_chord ha hb h ht he s hs
  have hp := profile_neglog_nn ha hb hs
  exact ⟨fun hts => (hu.1 hts).trans (mul_le_of_le_one_left hp (sub_le_self _ ht.1)),
    fun hst => (hu.2 hst).trans (mul_le_of_le_one_left hp ht.2)⟩

end QuantumCommon
