import SpinContact
import SpinInterfaces

noncomputable section
namespace SpinLattice
open Real QuantumCommon SpinGrouped Set AngleContact
set_option maxHeartbeats 1800000
variable {n m h k M N w : ℕ} {p q c s u v ℓ a b r L η δ R ρ : ℝ}

theorem slack_energy {E : ℝ} (hn : 0 < n) (k : Block n) (i j : Level (n:=n) k)
    (hj : retained p E (place k j)) (d : ℕ) (hd : i.val+d = j.val) :
    (n:ℝ)*contactEnergy p (blockFraction (n:=n) k) (levelFraction k i) + spinSlope p*d ≤
      (n:ℝ)*E+4*log ((n:ℝ)+1) := by
  have hp : 0 < (n:ℝ) := by positivity
  have g := (block_fraction hn k).2
  have y := (level_fraction k i).2
  change (n:ℝ)*spinDiv (blockFraction (n:=n) k) p + spinSlope p*j.val ≤ _ at hj
  rw [contactEnergy,← g,mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hp.ne',
    mul_right_comm _ (spinSlope p),y]
  rw [← hd,Nat.cast_add] at hj
  linarith only [hj]

theorem depth
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hn : 0 < n) (k : Block n)
    (i j I J : Level (n:=n) k) (U V : ℕ) (hU : i.val+U=I.val) (hV : j.val+V=J.val)
    (hi : retained p (bandLevel p q s a b r ℓ) (place k I))
    (hj : retained q (bandLevel p q s a b r ℓ) (place k J))
    (hL : 0 < L) (cube : L^3 = ((n-2*k.val:ℕ):ℝ))
    (tle : 4*(a+b)*log ((n:ℝ)+1) ≤ η*L) :
    min ℓ 1 * (((U:ℝ)+V)/n) ≤
      contactArc c s (levelFraction k i) - levelFraction k j + η/L^2 := by
  let z := blockFraction (n:=n) k
  let x := levelFraction k i
  let y := levelFraction k j
  obtain ⟨hz,he⟩ := block_fraction hn k
  have key := contact_identity hp hp' hq hq' h hz (level_fraction k i).1
  obtain ⟨_,_,_,_,_,hℓ,ha,hb,hr,hr',aa,bb,_⟩ := h
  have bnd : (a+b)*bandLevel p q s a b r ℓ ≤
      a*contactEnergy p z x + b*contactEnergy q z (contactArc c s x) := by
    rw [key]
    have sm : 0 ≤ 1-2*z := by unfold z; linarith [hz.2]
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (divergence_nonneg hr hr' hz.1 (by linarith [hz.2])))
      (mul_nonneg (mul_nonneg sm (spin_slope_pos hr hr').le) (sq_nonneg _))) (by positivity)
  have p₁ := mul_le_mul_of_nonneg_left (slack_energy hn k i I hi U hU) ha.le
  have q₁ := mul_le_mul_of_nonneg_left (slack_energy hn k j J hj V hV) hb.le
  have e : b*contactEnergy q z (contactArc c s x) =
      b*contactEnergy q z y + (1-2*z)*(contactArc c s x-y) := by
    unfold contactEnergy
    linear_combination (1-2*z)*(contactArc c s x-y)*bb
  rw [e] at bnd
  have g : (n:ℝ)*(1-2*z)=L^3 := by rw [← he,cube,mul_div_cancel₀ _ (by positivity)]
  have gx := congrArg (fun t : ℝ => t*(contactArc c s x-y)) g
  have a₁ := congrArg (fun t : ℝ => t*U) aa
  have b₁ := congrArg (fun t : ℝ => t*V) bb
  have f : min ℓ 1*((U:ℝ)+V) ≤ L^3*(contactArc c s x-y)+η*L := by
    change a*((n:ℝ)*contactEnergy p z x + _) ≤ _ at p₁
    change b*((n:ℝ)*contactEnergy q z y + _) ≤ _ at q₁
    linarith only [mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg (α:=ℝ) n),p₁,q₁,gx,a₁,b₁,
      tle,mul_le_mul_of_nonneg_right (min_le_left ℓ 1) (Nat.cast_nonneg (α:=ℝ) U),
      mul_le_mul_of_nonneg_right (min_le_right ℓ 1) (Nat.cast_nonneg (α:=ℝ) V)]
  rw [← mul_div_assoc]
  have s₁ : L^3 ≤ (n:ℝ) := cube.le.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) s₁)
  rw [div_le_iff₀' (by positivity),mul_add (L^3)]
  rw [show L^3*(η/L^2)=η*L by field_simp]
  exact f

end SpinLattice
