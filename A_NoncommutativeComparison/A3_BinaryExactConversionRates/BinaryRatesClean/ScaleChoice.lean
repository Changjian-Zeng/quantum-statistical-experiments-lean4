import BridgeAudit
noncomputable section
namespace RegularBridge
open WindowBridge Real Filter Topology

structure MeshScale (g L B h : ℝ) : Prop where
  hp : 0 < h
  hl : h < 1
  small : h*L ≤ 1/5
  width : h*max (5*L^2) (B+g) < g/4

theorem choose_scale {g : ℝ} (hg : 0 < g) (L B : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ MeshScale g L B (1/(m:ℝ)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (max (5*L) (max (5*L^2) (B+g)/(g/4))))
  obtain ⟨a,b⟩ := max_lt_iff.mp hm
  obtain ⟨c,d⟩ := max_lt_iff.mp b
  have mp : 0 < (m:ℝ) := by linarith
  refine ⟨m,by exact_mod_cast (show (1:ℕ) < m by exact_mod_cast a),
    by positivity,(div_lt_one mp).mpr a,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ mp).mpr (by linarith)
  · rw [div_mul_eq_mul_div,one_mul]
    exact (div_lt_iff₀ mp).mpr (by linarith [(div_lt_iff₀ (by positivity : 0 < g/4)).mp d])

theorem scale_bounds {g L B h C v e : ℝ} {N : ℕ}
    (m : MeshScale g L B h) (hn : 0 < N) (hc : C ≤ N*B) (hv : 0 ≤ v)
    (loss : v+e < g*N/4) :
    let t := (g/4-g)*N+v
    let d := N*h*max (5*L^2) (B+g)
    h*(C-t) ≤ d ∧ 0 ≤ d ∧ N*(5*h*L^2) ≤ d ∧ t+d+e < -g*N/4 := by
  dsimp only
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have hp := m.hp
  have a := le_max_left (5*L^2) (B+g)
  have b := le_max_right (5*L^2) (B+g)
  have w := mul_lt_mul_of_pos_left m.width np
  have gp := (show 0 ≤ h*max (5*L^2) (B+g) by positivity).trans_lt m.width
  have gN := mul_pos gp np
  refine ⟨?_,by positivity,?_,?_⟩
  · have l : C-((g/4-g)*N+v) ≤ N*max (5*L^2) (B+g) := by
      linarith only [hc,hv,gN,mul_le_mul_of_nonneg_left b np.le]
    linarith only [mul_le_mul_of_nonneg_left l hp.le]
  · linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ (N:ℝ)*h by positivity)]
  · linarith only [w,loss]

theorem log_small {g : ℝ} (hg : 0 < g) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A * log ((N:ℝ)+1) < g*N/4 := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have l := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN).const_mul A
  have b := l.eventually_lt_const (show A*0 < g/8 by linarith)
  filter_upwards [b,eventually_ge_atTop (1:ℕ)] with N hn hp
  change A * (log ((N:ℝ)+1) / (N+1)) < g/8 at hn
  rw [← mul_div_assoc] at hn
  have np : (1:ℝ) ≤ N := by exact_mod_cast hp
  nlinarith [(div_lt_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp hn]

theorem poly_loss {g : ℝ} (hg : 0 < g) (p q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ v e : ℝ, 0 < v → 0 < e →
      v ≤ ((N:ℝ)+1)^p → e ≤ ((N:ℝ)+1)^q → log v + log e < g*N/4 := by
  filter_upwards [log_small hg ((p:ℝ)+q)] with N hn
  intro v e hv he vp eq
  have a := add_le_add (log_le_log hv vp) (log_le_log he eq)
  rw [log_pow,log_pow,← add_mul] at a
  exact a.trans_lt hn

end RegularBridge
#print axioms RegularBridge.MeshScale
#print axioms RegularBridge.choose_scale
#print axioms RegularBridge.scale_bounds
#print axioms RegularBridge.log_small
#print axioms RegularBridge.poly_loss
