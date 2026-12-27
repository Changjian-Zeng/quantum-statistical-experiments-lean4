import CtPositive

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

def EffBlock (X : T → Sq I) (Y : T → Sq J) (r₀ r β : ℝ) : Prop :=
  ∃ s : ℝ, r₀ < s ∧ s < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ b : ℕ,
    ∀ᶠ n : ℕ in atTop, ∃ a : ℕ, (a:ℝ) ≤ C * ((⌊s*n⌋₊:ℝ)*δ+1) ∧
      plainBlocks X Y (a+(b+(⌈β*n⌉₊+n))) ⌊s*n⌋₊

theorem amortized_slope {q s β C δ : ℝ} (a b n : ℕ) (hn : 0 < n)
    (hq : 0 < q) (hs : 0 < s) (hb : 0 < β) (hc : 0 < C) (hd : 0 < δ)
    (ha : (a:ℝ) ≤ C * ((⌊s*n⌋₊:ℝ)*δ+1))
    (hbig : q*(b+C+1)+1 < (s-q*(1+β+C*s*δ))*(n:ℝ)) :
    q < (⌊s*n⌋₊:ℝ) / ↑(a+(b+(⌈β*n⌉₊+n)):ℕ) := by
  have hn' : 0 < a+(b+(⌈β*n⌉₊+n)) := by omega
  refine (lt_div_iff₀ (Nat.cast_pos.mpr hn')).mpr ?_
  simp only [Nat.cast_add]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ β*(n:ℝ) by positivity)
  have hfloor := Nat.lt_floor_add_one (s*n)
  have hfl := Nat.floor_le (show 0 ≤ s*(n:ℝ) by positivity)
  have ha' : (a:ℝ) ≤ C*(s*n*δ+1) :=
    ha.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hfl hd.le) le_rfl) hc.le)
  linarith only [mul_le_mul_of_nonneg_left ha' hq.le,
    mul_le_mul_of_nonneg_left hceil.le hq.le, hfloor, hbig]

theorem eff_lower (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {q β r₀ r : ℝ} (hq : 0 < q) (hb : 0 < β) (hq' : q*(1+β) < r₀)
    (h : EffBlock X Y r₀ r β) :
    ENNReal.ofReal q ≤ asymptoticRateOf (plainBlocks X Y) := by
  obtain ⟨s,hs,_,C,hC,h⟩ := h
  have hs' : 0 < s := (show 0 < q*(1+β) by positivity).trans (hq'.trans hs)
  have h₀ : ∀ᶠ δ : ℝ in 𝓝[>] 0, q*(1+β+C*s*δ) < s := by
    have hc : Continuous (fun δ : ℝ => q*(1+β+C*s*δ)) := by fun_prop
    exact (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually
      (gt_mem_nhds (by simpa using hq'.trans hs))
  obtain ⟨δ,hd,hsd,b,hn⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
    self_mem_nhdsWithin).and (h₀.and h)).exists
  obtain ⟨N,hN⟩ := exists_nat_gt ((q*(b+C+1)+1)/(s-q*(1+β+C*s*δ)))
  obtain ⟨n,hN',hn',a,ha,hblk⟩ :=
    ((eventually_ge_atTop N).and ((eventually_gt_atTop 0).and hn)).exists
  have hbig := (div_lt_iff₀ (sub_pos.mpr hsd)).mp (hN.trans_le (Nat.cast_le.mpr hN'))
  rw [mul_comm (n : ℝ)] at hbig
  have hqlo := amortized_slope a b n hn' hq hs' hb hC hd ha hbig
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  have hpos : 0 < a+(b+(⌈β*n⌉₊+n)) := by omega
  refine (ENNReal.ofReal_le_ofReal hqlo.le).trans ?_
  exact le_sSup ⟨_,⟨_,_,hpos,hblk,rfl⟩,rfl⟩

theorem rate_of_blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∀ r₀ r β : ℝ, 0 < r₀ → r₀ < r → ENNReal.ofReal r < freeRate X Y →
      0 < β → EffBlock X Y r₀ r β) :
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y := by
  refine le_antisymm (ordinary_le_free X hy) ?_
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have er := ENNReal.ofReal_toReal (hr'.trans_le le_top).ne
  have eq := ENNReal.ofReal_toReal (hq'.trans_le le_top).ne
  have hqr := (ENNReal.toReal_lt_toReal (hq'.trans_le le_top).ne
    (hr'.trans_le le_top).ne).mpr hq'
  have hp : 0 < q.toReal := ENNReal.ofReal_pos.mp (by rw [eq]; exact bot_le.trans_lt hq)
  obtain ⟨r₀,h₀,h₁⟩ := exists_between hqr
  obtain ⟨β,hβ,hβ'⟩ := exists_between (sub_pos.mpr ((one_lt_div hp).mpr h₀))
  have hβ'' : q.toReal*(1+β) < r₀ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp (by linarith only [hβ'])
  exact hq.not_ge (eq.symm.trans_le
    (eff_lower hx hy hp hβ hβ'' (h r₀ r.toReal β (hp.trans h₀) h₁ (er.trans_lt hr') hβ)))

end CentralTargetRates
