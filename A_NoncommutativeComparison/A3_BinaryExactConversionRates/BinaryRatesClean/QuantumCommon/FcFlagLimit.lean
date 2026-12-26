import QuantumCommon.FcLimit

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

theorem fcFlag_limit (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∃ t, FcAt X Y J t) (hs : 0 ≤ s) :
    fcLimit (fcRows X (fcMass J s)) Y J = max 0 (fcLimit X Y J - s) := by
  have hp i := (fcMass_pos J s i).le
  have hu := fcMass_le J hs
  have hh : ∃ t, FcAt (fcRows X (fcMass J s)) Y J t := by
    obtain ⟨t,ht⟩ := h
    refine ⟨t,ht.1,?_⟩
    rw [fcRows_fits_iff hx hy hp hu (fun i => (fcMass_pos J _ i).le) (fcMass_le J ht.1)]
    exact fcFits_mono hx ht.2 fun i => mul_le_of_le_one_right (fcMass_pos _ _ _).le (hu i)
  have hl := (fcLimit_spec (fcRows_state hx hp hu) hy hh).1
  have hr := (fcLimit_spec hx hy h).1
  refine tendsto_nhds_unique hl ?_
  apply (tendsto_const_nhds.max (hr.sub_const s)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  change max 0 (fcBlockCost X Y J n / n - s) = _
  unfold fcBlockCost
  rw [fcRows_power_cost hx (fcBlock_state hy n) hs n (fcBlock_finite hx hy h n)]
  have hd (x : ℝ) : max 0 (x / n - s) = max 0 (x - n*s) / n := by
    rcases le_total (n*s) x with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_right
        (sub_nonneg.mpr ((le_div_iff₀ hn').mpr (by rwa [mul_comm]))),
        sub_div,mul_comm (n:ℝ) s,mul_div_cancel_right₀ _ hn'.ne']
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_left
        (sub_nonpos.mpr ((div_le_iff₀ hn').mpr (by rwa [mul_comm]))),zero_div]
  exact hd _

theorem fcLimit_zero_criterion (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : ∃ t, FcAt X Y J t) :
    fcLimit X Y J = 0 ↔ ∀ s : ℝ, 0 < s →
      ∀ᶠ n : ℕ in atTop, plainBlocks (fcRows X (fcMass J s)) Y n n := by
  constructor
  · exact fun hz _ hs => fcLimit_above hx hy h (by rwa [hz])
  · intro hw
    have hl := (fcLimit_spec hx hy h).2.1
    by_contra! hn
    have hp : 0 < fcLimit X Y J/2 := half_pos (lt_of_le_of_ne hl (Ne.symm hn))
    obtain ⟨n,he,hh⟩ := ((hw _ hp).and (eventually_gt_atTop 0)).exists
    exact fcLimit_below hx hy h hp.le (by linarith) hh he

end QuantumCommon
