import SpinInterfaces
import SpinPartition
import SpinContact

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 1450000

theorem shift {p L x ρ z τ ε d : ℝ} {n h k : ℕ}
    (e : Cut n p L) (b : Block n) (start : ℕ) (pos : 0 < e.count b)
    (high : start ≤ n-2*b.val) (low : e.count b ≤ start+1)
    (order : ∀ i, (e.point b i).val = start-i.val)
    (near : ∀ i, |levelFraction b (e.point b i) - x| < ρ)
    (hh : h = n-2*b.val) (hk : (h:ℝ)-d ≤ k)
    (hx : 2*ρ ≤ x) (hx' : x ≤ 1-2*ρ)
    (hz : 0 < z) (hz' : z < 1/2) (ht : 0 < τ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 1 ≤ d)
    (width : (τ+10)*d+4 ≤ ρ*h) :
    ∃ D : Bounds (n-2*b.val) k (e.count b) ⌊ε*d⌋₊,
      ⇑(e.point b) = D.line.src ∧ (D.stop:ℤ)-D.start = ⌊d*(-((1-2*z)*x)+τ)⌋ := by
  refine shifted_bounds e b _ pos high low order ?_
  intro i
  have hr := (abs_nonneg _).trans_lt (near i)
  have dn := zero_lt_one.trans_le hd
  have pw : (⌊ε*d⌋₊:ℝ) ≤ d :=
    (Nat.floor_le (mul_pos he dn).le).trans (mul_le_of_le_one_left dn.le he')
  have db := displacement_bound hz hz' ht (x := x)
    ⟨by linarith only [hr,hx],by linarith only [hr,hx']⟩
  unfold displacement at db
  obtain ⟨u,v⟩ := abs_le.mp db
  have a := mul_le_mul_of_nonneg_left u dn.le
  have g := mul_le_mul_of_nonneg_left v dn.le
  have lo := Int.lt_floor_add_one (d*(-((1-2*z)*x)+τ))
  have up := Int.floor_le (d*(-((1-2*z)*x)+τ))
  have id := (level_fraction b (e.point b i)).2
  rw [← (show (h:ℝ) = ((n-2*b.val:ℕ):ℝ) by rw [hh])] at id
  obtain ⟨i₀,i₁⟩ := abs_lt.mp (near i)
  have h₀ := mul_le_mul_of_nonneg_left (show ρ ≤ levelFraction b (e.point b i) by
    linarith only [i₀,hx]) (Nat.cast_nonneg (α := ℝ) h)
  have h₁ := mul_le_mul_of_nonneg_left (show levelFraction b (e.point b i) ≤ 1-ρ by
    linarith only [i₁,hx']) (Nat.cast_nonneg (α := ℝ) h)
  rw [id] at h₀ h₁
  constructor
  · apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    linarith only [pw,h₀,width,lo,a,hd]
  apply Int.cast_le (R := ℝ) |>.mp
  push_cast
  linarith only [pw,h₁,width,up,g,hk,hd]

end SpinLattice

