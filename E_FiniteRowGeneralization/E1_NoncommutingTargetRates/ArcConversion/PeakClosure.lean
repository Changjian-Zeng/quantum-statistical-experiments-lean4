import PeakPerturb
import PeakComparison
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open CircleRead TargetForms PeakForms CircleLimits
variable {L : Type} [Fintype L] {c : L → ℝ} {b : L} {X Y : Packet L}

open PacketSystems WordFixed
variable [DecidableEq L] [Nonempty X.D] [Nonempty Y.D] {f : Packet L → ℝ}

theorem upper_scaled_beneath [Nontrivial L] (p : upperTables b X Y 1)
    {a : ℝ} (ha : 0 < a) (h : (Fintype.card Y.D : ℝ) < a) :
    RowCompare.cancel lower
      (state ⟨mirror b Y,inferInstanceAs (Nonempty Y.D)⟩)
      (state ⟨stretchBy (fun _ => a) (fun _ => ha) (mirror b X),inferInstanceAs (Nonempty X.D)⟩) := by
  apply spectral_beneath
  intro w g u e r
  have t := upper_ordinary p (r.ordinary u e) e
  have q := r.uniform (.inl r.mono) (mirror b X).hp ha
  rw [e,Real.rpow_one] at q
  exact t.trans_lt ((mul_lt_mul_of_pos_right h (r.pos (mirror b X) (inferInstanceAs (Nonempty X.D)))).trans_eq q.symm)

theorem peak_estimate [Nontrivial L] (p : upperTables b X Y 1) (r : Peak c f)
    (hb : c b = 1) (hs : ∑ i, c i = 0) :
    f Y ≤ 2 * ((Fintype.card X.D : ℝ) * Fintype.card Y.D) * f X := by
  let a := 2 * (Fintype.card Y.D : ℝ)
  have d : 0 < (Fintype.card Y.D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : 0 < a := mul_pos _root_.two_pos d
  have t := r.amplify hb hs (upper_scaled_beneath p ha (by unfold a;linarith))
  change radius b f (mirror b Y) ≤ (Fintype.card X.D : ℝ) *
    radius b f (stretchBy (fun _ => a) (fun _ => ha) (mirror b X)) at t
  rw [(r.top hb).scale (mirror b X) (inferInstanceAs (Nonempty X.D)) a ha] at t
  unfold radius a at t
  rw [mirror_twice,mirror_twice] at t
  exact t.trans_eq (by ring)

omit [Nonempty X.D] [Nonempty Y.D] in
theorem upper_iteration (p : upperTables b X Y 1) (n : ℕ) :
    upperTables b (compress X n) (compress Y n) 1 := by
  intro u hn hd hu s
  have h := p u hn hd hu s
  rw [one_mul] at h
  rw [one_mul,elevated_compress b s (one_pos.trans hd) hu,
    elevated_compress b s (one_pos.trans hd) hu,Real.log_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem peak_equal (p : upperTables b X Y 1) (r : Peak c f)
    (hb : c b = 1) (hs : ∑ i, c i = 0) : f Y ≤ f X := by
  have nt : Nontrivial L := by
    rcases subsingleton_or_nontrivial L with h|h
    · have e := Finset.sum_eq_single (s:=Finset.univ) (f:=c) b
        (fun i _ ne => (ne (h.elim i b)).elim) (by simp)
      exact (one_ne_zero (hb.symm.trans (e.symm.trans hs))).elim
    exact h
  refine CircleLimits.remove_power (r.nn Y) (r.pos X inferInstance) _root_.two_pos
    (Fintype.card X.D ^ 2 + Fintype.card Y.D ^ 2) fun n _ => ?_
  let _ := compress_nonempty X n
  let _ := compress_nonempty Y n
  have z := peak_estimate (upper_iteration p n) r hb hs
  have eq (A : Packet L) : f (compress A n) = f A ^ n := by
    simpa only [radius,mirror_twice] using r.compressed b A n
  rw [eq,eq] at z
  rw [pow_add]
  apply z.trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity)) (by norm_num)) (pow_nonneg (r.nn X) n)
  · change (Fintype.card (PairClass X.D n) : ℝ) ≤ _
    exact_mod_cast card_pairClass X.D n
  change (Fintype.card (PairClass Y.D n) : ℝ) ≤ _
  exact_mod_cast card_pairClass Y.D n

end OrderFamily
