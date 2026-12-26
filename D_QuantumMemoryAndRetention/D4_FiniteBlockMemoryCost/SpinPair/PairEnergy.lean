import PairCut
noncomputable section
namespace SpinPair
open Real QuantumCommon SpinGrouped SpinLattice
set_option maxHeartbeats 1700000

variable {p q c s L x r ρ σ β C T d μ : ℝ} {n : ℕ}

def Peak (p L r x ρ σ : ℝ) :=
  ∀ t : ℝ, |t-r| < σ → L < contactEnergy p t (x+ρ)

theorem peak_radius (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r)
    (hr' : r < 1/2) (hρ : 0 < ρ) (eq : contactEnergy p r x = L) :
    ∃ σ : ℝ, 0 < σ ∧ Peak p L r x ρ σ := by
  have hi : L < contactEnergy p r (x+ρ) := by
    rw [← eq,contactEnergy,contactEnergy]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hρ)
      (mul_pos (by linarith) (spin_slope_pos hp hp'))) _
  have cont : ContinuousAt (fun t : ℝ => contactEnergy p t (x+ρ)) r := by
    have t : r / p ≠ 0 := (div_pos hr hp).ne'
    have u : (1-r)/(1-p) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    unfold contactEnergy spinDiv
    fun_prop (disch := first | assumption | positivity)
  obtain ⟨σ,hσ,g⟩ := Metric.eventually_nhds_iff.mp (cont.eventually (lt_mem_nhds hi))
  exact ⟨σ,hσ,fun t h => g (show dist t r < σ by rwa [Real.dist_eq])⟩

theorem peak_rate {e : Cut n p L} (hp : 0 < p) (hp' : p < 1/2)
    (hn : 0 < n) (he : Inner e r x ρ) (ho : Ordered e) (le : x+ρ ≤ 1)
    (peak : Peak p L r x ρ σ) (k : Block n) (i : Fin (e.count k))
    (sel : |blockFraction (n:=n) k-r| < σ) :
    (n:ℝ)*L ≤ rate p (place k (e.point k i)) + spinSlope p*(i.val+1:ℝ) := by
  obtain ⟨a,_,sz,eq⟩ := ho k
  have ha : i.val ≤ a := by omega
  have neg : (n:ℝ)*L ≤ (n:ℝ)*spinDiv (blockFraction (n:=n) k) p + spinSlope p*(a+1:ℝ) := by
    by_contra! g
    let Z := blockFraction (n:=n) k
    have sn := spin_slope_pos hp hp'
    have hi := mul_lt_mul_of_pos_left (peak Z sel) (by positivity : 0 < (n:ℝ))
    rw [contactEnergy,mul_add,← (block_fraction hn k).2,← mul_assoc,← mul_assoc,
      mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hi
    have aa : (a:ℝ)+1 < (H k:ℝ)*(x+ρ) := by
      apply (mul_lt_mul_iff_right₀ sn).mp
      linarith only [hi,g]
    have bb : a+1 ≤ H k := by
      exact_mod_cast (aa.trans_le (mul_le_of_le_one_right (by positivity) le)).le
    let j : Level (n:=n) k := ⟨a+1,Nat.lt_succ_of_le bb⟩
    have aj : (j.val:ℝ) = a+1 := by simp [j]
    have A : 0 < (H k:ℝ) := by exact_mod_cast (show 0 < H k by omega)
    have upper : levelFraction k j < x+ρ := (div_lt_iff₀' A).mpr (aj.trans_lt aa)
    have lower : levelFraction k (e.point k i) ≤ levelFraction k j := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (show (e.point k i).val ≤ j.val by rw [eq]; unfold j; simp; omega)
    obtain ⟨close,ang,_⟩ := (he k _).mp ⟨i,rfl⟩
    have hj : retained p L (place k j) := by
      change (n:ℝ)*spinDiv (blockFraction (n:=n) k) p + spinSlope p*j.val ≤ _
      rw [aj]
      exact g.le.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_nonneg (by simp))))
    obtain ⟨l,hl⟩ := (he k j).mpr ⟨close,abs_lt.mpr (by
      constructor <;> linarith only [(abs_lt.mp ang).1,lower,upper]),hj⟩
    have o := eq l
    rw [hl] at o
    change a+1 = a-l.val at o
    omega
  change _ ≤ (n:ℝ)*spinDiv (blockFraction (n:=n) k) p + spinSlope p*(e.point k i).val + _
  rw [eq,Nat.cast_sub ha]
  linarith only [neg]

theorem good_bound {e : Cut n p L} (hp : 0 < p) (hp' : p < 1/2)
    (hn : 0 < n) (he : Inner e r x ρ) (ho : Ordered e) (le : x+ρ ≤ 1)
    (peak : Peak p L r x ρ σ) (hC : 1 ≤ C)
    (bound : exp (-(n:ℝ)*L + spinSlope p*(T+1)) ≤ exp (-β*d)*μ)
    (hμ : 0 < μ) : Good p L T (factor β C d*μ) (trim e r σ) := by
  apply trim_good
  intro k i sel lt
  apply (weight_upper hp hp' hn _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (exp_pos _).le hC) hμ.le)
  apply le_trans _ bound
  apply exp_le_exp.mpr
  linarith only [peak_rate hp hp' hn he ho le peak k i sel,
    mul_le_mul_of_nonneg_left lt.le (spin_slope_pos hp hp').le]

end SpinPair
