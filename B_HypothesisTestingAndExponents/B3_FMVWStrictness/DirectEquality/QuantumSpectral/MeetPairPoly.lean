import QuantumSpectral.MeetDiff

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius
variable {P Q R A Y X : Space d} {c s ε : ℝ} {f g : Space d → ℂ}

open Filter Topology

theorem meetDiff_approx (e : MeetDecay P Q R c) (hc : c ∈ Ioo (0:ℝ) 1)
    (hf : Poly f) {E : Set (Space d)} (ce : IsCompact E) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Y ∈ E, ‖f (R*Y) - f ((P*Q)^n * Y)‖ < ε := by
  obtain ⟨b,hb⟩ := ce.exists_bound_of_continuousOn continuous_id.continuousOn
  have uc := (isCompact_closedBall (0 : Space d) b).uniformContinuousOn_of_continuous
    hf.cont.continuousOn
  obtain ⟨δ,hd,u⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const b
  rw [zero_mul] at l
  filter_upwards [l.eventually (gt_mem_nhds hd)] with n hn
  intro Y hy
  have v : ‖Y‖ ≤ b := hb Y hy
  have r : R*Y ∈ Metric.closedBall 0 b := by
    rw [Metric.mem_closedBall,dist_zero_right];exact (e.smallR _).trans v
  have s (k : ℕ) : ‖(P*Q)^k * Y‖ ≤ b := by
    induction k with
    | zero => simpa using v
    | succ k ih =>
      rw [pow_succ',Matrix.mul_assoc,Matrix.mul_assoc]
      exact (e.smallP _).trans ((e.smallQ _).trans ih)
  have t : (P*Q)^n * Y ∈ Metric.closedBall 0 b := by
    rw [Metric.mem_closedBall,dist_zero_right];exact s n
  rw [← dist_eq_norm_sub]
  apply u _ r _ t
  rw [dist_comm,dist_eq_norm_sub]
  exact lt_of_le_of_lt ((e.rate n Y).trans
    (mul_le_mul_of_nonneg_left v (pow_nonneg hc.1.le _))) hn

def meetPairPoly (P Q R : Space d) (f g : Space d → ℂ) (n : ℕ) (Y : Space d) :=
  f (R*Y) + meetDiff P Q f n Y + meetDiff Q P g n Y

theorem meetPairPoly_bound (e : MeetDecay P Q R c) (rh : Rᴴ=R) (ri : R*R=R)
    (hc : c ∈ Ioo (0:ℝ) 1) (hf : Poly f) (hg : Poly g)
    (bf : ∀ Z, ‖Z‖ ≤ 1 → ‖f Z‖ ≤ (1-c)/32)
    (bg : ∀ Z, ‖Z‖ ≤ 1 → ‖g Z‖ ≤ (1-c)/32)
    (n : ℕ) (hy : ‖Y‖ ≤ 1) : ‖meetPairPoly P Q R f g n Y‖ ≤ 1/2 := by
  have hp := sub_pos.mpr hc.2
  have hn : 0 ≤ (1-c)/32 := by positivity
  have l := meetDiff_bound e rh ri hc hf hn bf n hy
  have r := meetDiff_bound e.swap rh ri hc hg hn bg n hy
  have eq : 4*((1-c)/32)/(1-c) = 1/8 := by field_simp;ring
  rw [eq] at l r
  exact (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (bf _ ((e.smallR _).trans hy)) l)) r) (by linarith [hc.1]))

theorem meetPairPoly_separate (e : MeetDecay P Q R c) (rh : Rᴴ=R) (ri : R*R=R)
    (hc : c ∈ Ioo (0:ℝ) 1) (hf : Poly f) (hg : Poly g) (px : P*X=X) (qx : Q*X=X)
    (rx : R*X=X) (fx : f X=1) (sync : ∀ Y, f (R*Y) = g (R*Y))
    {E F : Set (Space d)} (ce : IsCompact E) (cf : IsCompact F)
    (eb : ∀ Z, ‖Z‖ ≤ 1 → Z ∈ E) (fb : ∀ Z, ‖Z‖ ≤ 1 → Z ∈ F)
    (ep : ∀ Z ∈ E, ‖Z‖ ≤ 1 ∨ P*Z=Z) (fq : ∀ Z ∈ F, ‖Z‖ ≤ 1 ∨ Q*Z=Z)
    (bf : ∀ Z ∈ E, ‖f Z‖ ≤ (1-c)/32) (bg : ∀ Z ∈ F, ‖g Z‖ ≤ (1-c)/32) :
    X ∉ hull (E ∪ F) := by
  intro k
  obtain ⟨n,l,r⟩ := ((meetDiff_approx e hc hf ce (by norm_num : (0:ℝ)<1/4)).and
    (meetDiff_approx e.swap hc hg cf (by norm_num : (0:ℝ)<1/4))).exists
  have hp : Poly (meetPairPoly P Q R f g n) :=
    (((MatrixPoly.const R).mul MatrixPoly.id).pull hf).add (meetDiff_poly P Q hf n)
      |>.add (meetDiff_poly Q P hg n)
  have hx : meetPairPoly P Q R f g n X = 1 := by
    rw [meetPairPoly,meetDiff_zero P f n qx,meetDiff_zero Q g n px,rx,fx,add_zero,add_zero]
  have ball := fun {Y : Space d} (hy : ‖Y‖ ≤ 1) => meetPairPoly_bound e rh ri hc hf hg
    (fun _ u => bf _ (eb _ u)) (fun _ u => bg _ (fb _ u)) n hy
  have a : ‖meetPairPoly P Q R f g n X‖ ≤ 1/2 := by
    apply k _ hp
    rintro Y (hy|hy)
    · rcases ep Y hy with h|h
      · exact ball h
      rw [meetPairPoly,meetDiff_fixed Q f n h,meetDiff_zero Q g n h,add_zero,
        show f (R*Y) + (f Y - f ((P*Q)^n*Y)) = f Y + (f (R*Y) - f ((P*Q)^n*Y)) by ring]
      exact (norm_add_le _ _).trans ((add_le_add (bf Y hy) (l Y hy).le).trans
        (by linarith [hc.1]))
    · rcases fq Y hy with h|h
      · exact ball h
      rw [meetPairPoly,meetDiff_fixed P g n h,meetDiff_zero P f n h,add_zero,sync,
        show g (R*Y) + (g Y - g ((Q*P)^n*Y)) = g Y + (g (R*Y) - g ((Q*P)^n*Y)) by ring]
      exact (norm_add_le _ _).trans ((add_le_add (bg Y hy) (r Y hy).le).trans
        (by linarith [hc.1]))
  rw [hx,norm_one] at a
  norm_num at a

end QuantumSpectral
