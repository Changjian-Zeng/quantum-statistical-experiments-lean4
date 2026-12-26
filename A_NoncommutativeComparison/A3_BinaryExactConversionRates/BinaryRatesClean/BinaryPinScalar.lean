import PairPinSupply
import AnchorCharacterShift
import TestPower

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon BlockDiagMemory QCert AnchorLift Real
open JointGrid (Packet)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000

theorem scalar_real (χ : Space →+* ℝ) (h : ∀ x, 0 ≤ χ x) (r : ℝ≥0) :
    χ (r • (1:Space)) = (r : ℝ) := by
  let f : ℝ≥0 →+* ℝ := χ.comp rowMap
  have mono : Monotone f := by
    intro a b hab
    obtain ⟨c,rfl⟩ := exists_add_of_le hab
    rw [map_add]
    exact le_add_of_nonneg_right (h _)
  have eq : f r = (r:ℝ) := by
    by_contra e
    have pos := abs_pos.mpr (sub_ne_zero.mpr e)
    obtain ⟨n,hn⟩ := exists_nat_gt (1/|f r - (r:ℝ)|)
    have p := (div_lt_iff₀ pos).mp hn
    let m := ⌊(n:ℝ≥0)*r⌋₊
    have a : (m:ℝ≥0) ≤ (n:ℝ≥0)*r := Nat.floor_le (by positivity)
    have b : (n:ℝ≥0)*r < (m:ℝ≥0)+1 := Nat.lt_floor_add_one _
    have u := mono a
    have v := mono b.le
    rw [map_mul,map_natCast,map_natCast] at u
    rw [map_mul,map_natCast,map_add,map_natCast,map_one] at v
    have a' := NNReal.coe_le_coe.mpr a
    have b' := NNReal.coe_lt_coe.mpr b
    push_cast at a' b'
    rcases le_total 0 (f r - (r:ℝ)) with q|q
    · rw [abs_of_nonneg q] at p
      linarith only [v,a',p]
    · rw [abs_of_nonpos q] at p
      linarith only [u,b',p]
  rw [Algebra.smul_def,mul_one]
  exact eq

def axis (t : ℝ) := label (exp t) 1 (exp_pos t) one_pos
def other (t : ℝ) := label 1 (exp t) one_pos (exp_pos t)

theorem axis_add (s t : ℝ) : axis (s+t) = axis s * axis t := by
  simp only [axis,label_mul,exp_add,one_mul]

theorem other_add (s t : ℝ) : other (s+t) = other s * other t := by
  simp only [other,label_mul,exp_add,one_mul]

theorem axis_zero : axis 0 = 1 := by simp only [axis,exp_zero,label_unit]

theorem axis_pair (t : ℝ) :
    axis t * other t = label (exp t) (exp t) (exp_pos t) (exp_pos t) := by
  simp only [axis,other,label_mul,one_mul,mul_one]

theorem axis_merge (t : ℝ) :
    Rel (axis t + other t) (label (exp t+1) (exp t+1) (by positivity) (by positivity)) := by
  simpa only [axis,other,add_comm 1 (exp t)] using label_merge (exp_pos t) one_pos one_pos (exp_pos t)

theorem label_axes (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    label a b ha hb = axis (log a) * other (log b) := by
  simp only [axis,other,label_mul,exp_log ha,exp_log hb,mul_one,one_mul]

theorem linear_gap (f : ℝ →+ ℝ) (h : ∀ t, 0 < t → f t ≤ 0 ∨ t ≤ f t) :
    ∀ t, f t = f 1 * t := by
  by_cases g : ∀ t, 0 ≤ t → 0 ≤ f t
  · exact AnchorRates.positive_additive f (map_add f) g
  push Not at g
  obtain ⟨s,hs,fs⟩ := g
  have sp : 0 < s := lt_of_le_of_ne hs (by rintro rfl; simp at fs)
  have neg : ∀ t, 0 ≤ t → f t ≤ 0 := by
    intro t ht
    by_contra! pos
    obtain ⟨n,hn⟩ := exists_nat_gt (f t / s)
    have p := (div_lt_iff₀ sp).mp hn
    let m := ⌊-((n:ℝ)*f s)/f t⌋₊
    have l : (m:ℝ) ≤ -((n:ℝ)*f s)/f t :=
      Nat.floor_le (div_nonneg (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) fs.le)) pos.le)
    have u : -((n:ℝ)*f s)/f t < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have v := h (n • s + (m+1) • t) (by
      simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact add_pos_of_pos_of_nonneg (pos.trans p) (by positivity))
    rw [map_add,map_nsmul,map_nsmul] at v
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at v
    rcases v with v|v
    · linarith only [v,(div_lt_iff₀ pos).mp u]
    · linarith only [v,(le_div_iff₀ pos).mp l,p,show 0 ≤ ((m:ℝ)+1)*t by positivity]
  intro t
  have w := AnchorRates.positive_additive (fun x => -f x)
    (fun x y => by rw [map_add,neg_add]) (fun u hu => neg_nonneg.mpr (neg u hu)) t
  rwa [neg_mul,neg_inj] at w

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.scalar_real
#print axioms PinnedRates.Faithful.axis
#print axioms PinnedRates.Faithful.other
#print axioms PinnedRates.Faithful.axis_add
#print axioms PinnedRates.Faithful.other_add
#print axioms PinnedRates.Faithful.axis_zero
#print axioms PinnedRates.Faithful.axis_pair
#print axioms PinnedRates.Faithful.axis_merge
#print axioms PinnedRates.Faithful.label_axes
#print axioms PinnedRates.Faithful.linear_gap
