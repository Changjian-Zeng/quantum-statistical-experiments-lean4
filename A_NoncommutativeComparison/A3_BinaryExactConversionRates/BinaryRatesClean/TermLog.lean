import ShearData

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid ExteriorPowers CircleLimits SphereMoments Real

variable {L : Type} [Fintype L] {I : Type*} {c : L → ℝ}
    {p : I → L → ℝ} {N M : I → ∀ W : Packet L, Sq W.D}

def termLog (p : I → L → ℝ) (N : I → ∀ W : Packet L, Sq W.D) (W : Packet L)
    (y : L → ℝ) (i : I) (z : W.D → ℂ) : ℝ :=
  log (exp (slope (p i) y) * inverseForm (N i W) z)

theorem envelope_pos_at (hd : 0 < ∑ l, c l) (d : CircleLaw c p N M)
    (W : Packet L) (y : L → ℝ) {z : W.D → ℂ} (hz : z ≠ 0) :
    0 < envelope p N W y z :=
  scale_positive (envelope_scale p N W y)
    (envelope_positive d.left (d.data hd).has.nonempty d.nn d.total d.upper W y) hz

theorem term_lower (hd : 0 < ∑ l, c l) (d : CircleLaw c p N M)
    (W : Packet L) (y : L → ℝ) (i : I) {z : W.D → ℂ} (hz : z ≠ 0) :
    log (envelope p N W y z) ≤ termLog p N W y i z :=
  log_le_log (envelope_pos_at hd d W y hz) (envelope_le_term d.left W y z i)

theorem term_approx (hd : 0 < ∑ l, c l) (d : CircleLaw c p N M)
    (W : Packet L) (y : L → ℝ) {z : W.D → ℂ} (hz : z ≠ 0) (ε : ℝ) (e : 0 < ε) :
    ∃ i, termLog p N W y i z < log (envelope p N W y z) + ε := by
  have : Nonempty I := (d.data hd).has.nonempty
  have pos := envelope_pos_at hd d W y hz
  have h : envelope p N W y z < exp (log (envelope p N W y z) + ε) :=
    (exp_log pos).symm.trans_lt (exp_lt_exp.mpr (lt_add_of_pos_right _ e))
  unfold envelope at h
  obtain ⟨_, ⟨i, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
  exact ⟨i, (log_lt_iff_lt_exp (pos.trans_le (envelope_le_term d.left W y z i))).mpr lt⟩

theorem term_cont (hd : 0 < ∑ l, c l) (d : CircleLaw c p N M)
    (W : Packet L) (y : L → ℝ) (i : I) {z : W.D → ℂ} (hz : z ≠ 0) :
    ContinuousAt (termLog p N W y i) z := by
  have pos := (envelope_pos_at hd d W y hz).trans_le (envelope_le_term d.left W y z i)
  have a : Continuous (fun v => exp (slope (p i) y) * inverseForm (N i W) v) := by
    unfold inverseForm mulVec dotProduct
    fun_prop
  exact a.continuousAt.log pos.ne'

end SphereCalculus

#print axioms SphereCalculus.termLog
#print axioms SphereCalculus.envelope_pos_at
#print axioms SphereCalculus.term_lower
#print axioms SphereCalculus.term_approx
#print axioms SphereCalculus.term_cont
