import SpinTube

noncomputable section
namespace SpinLattice
open QuantumCommon Real
set_option maxHeartbeats 900000

theorem spin_entry_bound {c s : ℝ} {h i j : ℕ} (hu : c^2+s^2 = 1)
    (hi : i ≤ h) (hj : j ≤ h) : |AngleCircle.entry c s h i j| ≤ 1 := by
  let u : Fin (h+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let v : Fin (h+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have e := spin_entry_gram hu h u u
  rw [ite_eq_left rfl] at e
  have l := Finset.single_le_sum
    (f := fun z : Fin (h+1) => spinEntry c s h u z * spinEntry c s h u z)
    (fun z _ => mul_self_nonneg _) (Finset.mem_univ v)
  have b : AngleCircle.entry c s h i j * AngleCircle.entry c s h i j ≤ 1 := l.trans_eq e
  apply abs_le.mpr
  constructor <;> nlinarith only [b]

def growthRate (ε : ℝ) := log (1+ε/8)

theorem growth_pos {ε : ℝ} (he : 0 < ε) : 0 < growthRate ε :=
  log_pos (by linarith)

theorem ratio_growth {t δ a ε z r : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hd : 0 < δ)
    (ha : 0 < a) (he : 0 < ε) (he' : ε ≤ 1) (hz : a ≤ z)
    (sm : δ ≤ ε/2*a^2) (gap : t*(1-t) ≤ (1-ε)*z^2) (near : z-r ≤ ε/8*a) :
    exp (growthRate ε) ≤ r / sqrt ((t+δ)*(1-t)) := by
  have zp := ha.trans_le hz
  have h1 := sub_pos.mpr ht'
  have den : 0 < sqrt ((t+δ)*(1-t)) := by positivity
  have up : sqrt ((t+δ)*(1-t)) ≤ (1-ε/4)*z := by
    refine sqrt_le_iff.mpr ⟨mul_nonneg (by linarith) zp.le,?_⟩
    have db := sm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hz 2)
      (by positivity : 0 ≤ ε/2))
    nlinarith only [db,mul_nonneg hd.le ht,gap,sq_nonneg (ε*z)]
  rw [growthRate,exp_log (by positivity),le_div_iff₀ den]
  refine (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 1+ε/8)).trans ?_
  nlinarith only [near,mul_le_mul_of_nonneg_left hz he.le,mul_nonneg (sq_nonneg ε) zp.le]

theorem wave_growth {c s : ℝ} {h j N : ℕ} {a L ε : ℝ} {R : ℝ → ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hj : j ≤ h)
    (hh : 0 < h) (hn : N ≤ h) (ha : 0 < a) (hl : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (sm : (tubeConstant a L ε + L) * (1/(h:ℝ)) ≤ ε/2*a)
    (floorR : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), a ≤ R t)
    (lip : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), ∀ u ∈ Set.Icc (0:ℝ) ((N:ℝ)/h),
      |R t - R u| ≤ L * |t-u|)
    (gap : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), t*(1-t) ≤ (1-ε)*(R t)^2)
    (root : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), R t = waveDrift c s t ((j:ℝ)/h) - t*(1-t)/R t)
    (size : 1/(h:ℝ) ≤ ε/2*a^2) (accuracy : tubeConstant a L ε / h ≤ ε/8*a) :
    (∀ i : ℕ, i ≤ N → 0 < AngleCircle.entry c s h i j) ∧
    (∀ i : ℕ, i < N → exp (growthRate ε) ≤
      AngleCircle.entry c s h (i+1) j / AngleCircle.entry c s h i j) := by
  have est := wave_tube hc hs hu hj hh hn ha hl he he' sm floorR lip gap root
  constructor
  · exact fun i hi => entry_positive hc hs hh (hi.trans hn) hj
      (fun k hk => (est k (hk.le.trans hi)).1)
  intro i hi
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have ft : (i:ℝ)/h ∈ Set.Icc (0:ℝ) ((N:ℝ)/h) :=
    ⟨by positivity,div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) hp.le⟩
  have ll : (i:ℝ)/h < 1 := (div_lt_one hp).mpr (Nat.cast_lt.mpr (hi.trans_le hn))
  have near := ((est i hi.le).2.2.1).trans accuracy
  rw [abs_sub_comm] at near
  rw [entry_step (hi.trans_le hn) hj,Nat.cast_succ,add_div]
  exact ratio_growth ft.1 ll (by positivity) ha he he' (floorR _ ft) size (gap _ ft)
    (le_of_abs_le near)

theorem wave_log_decay {c s : ℝ} {h i j u : ℕ} {a L ε : ℝ} {R : ℝ → ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hj : j ≤ h)
    (hh : 0 < h) (hn : i+u ≤ h) (ha : 0 < a) (hl : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (sm : (tubeConstant a L ε + L) * (1/(h:ℝ)) ≤ ε/2*a)
    (floorR : ∀ t ∈ Set.Icc (0:ℝ) (((i+u:ℕ):ℝ)/h), a ≤ R t)
    (lip : ∀ t ∈ Set.Icc (0:ℝ) (((i+u:ℕ):ℝ)/h), ∀ v ∈ Set.Icc (0:ℝ) (((i+u:ℕ):ℝ)/h),
      |R t - R v| ≤ L * |t-v|)
    (gap : ∀ t ∈ Set.Icc (0:ℝ) (((i+u:ℕ):ℝ)/h), t*(1-t) ≤ (1-ε)*(R t)^2)
    (root : ∀ t ∈ Set.Icc (0:ℝ) (((i+u:ℕ):ℝ)/h), R t = waveDrift c s t ((j:ℝ)/h) - t*(1-t)/R t)
    (size : 1/(h:ℝ) ≤ ε/2*a^2) (accuracy : tubeConstant a L ε / h ≤ ε/8*a) :
    0 < AngleCircle.entry c s h i j ∧
    log (AngleCircle.entry c s h i j) ≤ -(u:ℝ)*growthRate ε := by
  obtain ⟨pos,step⟩ := wave_growth hc hs hu hj hh hn ha hl he he' sm floorR lip gap root size accuracy
  have sum (k : ℕ) (hk : k ≤ u) :
      (k:ℝ)*growthRate ε + log (AngleCircle.entry c s h i j) ≤
      log (AngleCircle.entry c s h (i+k) j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t : i+k < i+u := by omega
      have l := log_le_log (exp_pos _) (step (i+k) t)
      rw [log_exp,log_div (pos _ (by omega)).ne' (pos _ t.le).ne'] at l
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [l,ih (by omega)]
  have last := log_nonpos (pos (i+u) le_rfl).le
    (le_of_abs_le (spin_entry_bound hu hn hj))
  exact ⟨pos _ (by omega),by linarith only [sum u le_rfl,last]⟩

end SpinLattice

#print axioms SpinLattice.wave_log_decay

#print axioms SpinLattice.spin_entry_bound
#print axioms SpinLattice.growthRate
#print axioms SpinLattice.growth_pos
#print axioms SpinLattice.ratio_growth
#print axioms SpinLattice.wave_growth
