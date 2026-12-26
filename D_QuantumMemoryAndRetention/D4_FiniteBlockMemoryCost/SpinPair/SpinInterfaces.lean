import SpinDirections
import SpinBox

noncomputable section
namespace SpinLattice
open Real AngleContact Set
set_option maxHeartbeats 1950000

variable {c s r z τ ν η δ d ε L κ : ℝ} {h k n m M N w : ℕ}

theorem cube_decay {T : ℝ} (hL : 0 < L) (h : L^3 ≤ T) :
    T ^ (-(2:ℝ)/3) ≤ 1/L^2 := by
  have t := pow_pos hL 3
  rw [show -(2:ℝ)/3=-(2/3:ℝ) by ring,Real.rpow_neg (t.trans_le h).le,← one_div]
  have a : (L^3) ^ (2/3:ℝ) = L^2 := by
    rw [← Real.rpow_natCast_mul hL.le]
    norm_num
  exact one_div_le_one_div_of_le (pow_pos hL _) (a.ge.trans
    (Real.rpow_le_rpow t.le h (by norm_num)))

theorem decay_le (hL : 0 < L) (h : L^3 ≤ n) (he : 0 < η) (hκ : κ ≤ η)
    (hd : 0 < d) (i : Fin M) (j : Fin N) :
    decay κ d n i j ≤ η*d*√(1/L^2+(i.val+(j.val:ℝ))/n) := by
  unfold decay
  apply mul_le_mul (mul_le_mul_of_nonneg_right hκ hd.le) _ (by positivity) (by positivity)
  exact sqrt_le_sqrt (add_le_add_left (cube_decay hL h) _)

theorem shift_size {x a b : ℝ} (hd : 0 < d) (hδ : δ ≤ 1) (h : |a/d-b| ≤ δ)
    (hb : |b| ≤ x) : |a| ≤ (1+x)*d := by
  have l : |a/d| ≤ 1+x := by
    rw [← sub_add_cancel (a/d) b]
    exact (abs_add_le _ _).trans (add_le_add (h.trans hδ) hb)
  rw [abs_div,abs_of_pos hd] at l
  exact (div_le_iff₀ hd).mp l

theorem displacement_bound {x : ℝ} (hz : 0 < z) (hz' : z < 1/2) (ht : 0 < τ)
    (hx : 0 < x ∧ x < 1) : |displacement z τ x| ≤ 1+τ := by
  have s := mul_pos (show 0 < 1-2*z by linarith) hx.1
  have t := (mul_le_of_le_one_left hx.1.le (show 1-2*z ≤ 1 by linarith)).trans hx.2.le
  unfold displacement
  exact abs_le.mpr (by constructor <;> linarith)

theorem Bounds.extent (e : Bounds h k M w) (hd : 0 < d) (hd' : δ ≤ 1)
    (width : (w:ℝ)+1 ≤ δ*d) (hz : 0 < z) (hz' : z < 1/2) (ht : 0 < τ)
    {x : ℝ} (hx : 0 < x ∧ x < 1)
    (stop : (e.stop:ℤ)-e.start = ⌊d*(-((1-2*z)*x)+τ)⌋)
    (size : (2+τ)*d + 2 < η*L) (a : Pair w) : |e.line.move a|+2 < η*L := by
  have t := shift_size hd hd' (e.move_direction hd width stop a)
    (displacement_bound hz hz' ht hx)
  linarith only [t,size]

theorem Bounds.vertical (e : Bounds h k M w) (hh : 0 < h) (j : Fin M) {y : ℝ}
    (hy : (e.start:ℝ)-j.val = h*y) : y ∈ Icc (0:ℝ) 1 := by
  have p : 0 < (h:ℝ) := by positivity
  rw [← initial_val] at hy
  have g : (e.initial j).val ≤ h := Nat.le_of_lt_succ (e.initial j).isLt
  have t : ((e.initial j).val:ℝ) ≤ h := by exact_mod_cast g
  have u : 0 ≤ ((e.initial j).val:ℝ) := by positivity
  rw [hy] at t u
  exact ⟨nonneg_of_mul_nonneg_right u p,(mul_le_mul_iff_right₀ p).mp (by simpa using t)⟩

def LocalPoints (e : Bounds h k M w) (f : Bounds h k N w)
    (n : ℕ) (c s r ν η δ L : ℝ) : Prop :=
  ∀ (i : Fin M) (j : Fin N), ∃ R y : ℝ, |R-r| ≤ δ ∧
    (e.start:ℝ)-i.val = h*X R ∧ (f.start:ℝ)-j.val = h*y ∧
    ν*((i.val+(j.val:ℝ))/n) ≤ Y c s R-y+η/L^2 ∧ Y c s R-y < η

def Angles (c s r z τ ν η δ : ℝ) : Prop :=
  ∀ {n m M N w : ℕ} (b : Fin (n/2+1)) (a : Fin (m/2+1))
    (e : Bounds (n-2*b.val) (m-2*a.val) M w)
    (f : Bounds (n-2*b.val) (m-2*a.val) N w)
    {d ε L κ : ℝ},
    1 ≤ d → d = (n:ℝ)-m → 0 < L → L^3 = ((n-2*b.val:ℕ):ℝ) →
    ε ≤ η → κ ≤ η → 0 < w → (w:ℝ)+1 ≤ δ*d → (2+τ)*d+2 < η*L →
    2*d*|(b.val:ℝ)/n-z|+2 ≤ δ*d →
    a.val = ⌊(m:ℝ)*((b.val:ℝ)/n)⌋₊ →
    (e.stop:ℤ)-e.start = ⌊d*(-((1-2*z)*X r)+τ)⌋ →
    (f.stop:ℤ)-f.start = ⌊d*(-((1-2*z)*Y c s r)+τ)⌋ →
    LocalPoints e f n c s r ν η δ L →
    ∀ i j, Region e.line f.line c s ε d (decay κ d n i j) i j

theorem interfaces (e₀ : Interior c s r) (hz : 0 < z) (hz' : z < 1/2)
    (ht : 0 < τ) (nu : 0 < ν) : ∃ δ η, 0 < δ ∧ 0 < η ∧ Angles c s r z τ ν η δ := by
  obtain ⟨K,T,σ,η,hσ,hη,cov,dir⟩ := directions e₀ ht z nu
  let δ := min σ 1
  have d₁ : δ ≤ 1 := min_le_right _ _
  have d₂ : δ ≤ σ := min_le_left _ _
  refine ⟨δ,η,lt_min hσ one_pos,hη,?_⟩
  intro n m M N w b a e f d ε L κ hd diff hL cube eps kap hw width size near target row col pts i j
  let _ : NeZero w := ⟨hw.ne'⟩
  have p := zero_lt_one.trans_le hd
  have x : 0 < ((n-2*b.val:ℕ):ℝ) := by rw [← cube]; positivity
  have hh := Nat.cast_pos.mp x
  have hn : 0 < n := lt_of_lt_of_le hh (Nat.sub_le _ _)
  have large : L^3 ≤ n := cube.le.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hgt := rounded_height b a hn p diff target near
  have k := shift_size p d₁ hgt (show |-(1-2*z)| ≤ 1 by
    rw [abs_neg,abs_of_pos (by linarith : 0 < 1-2*z)]
    linarith)
  have eb := e.extent p d₁ width hz hz' ht (X_range e₀.radius) row size
  have fb := f.extent p d₁ width hz hz' ht (Y_range e₀) col size
  obtain ⟨R,y,hr,hi,hj,low,close⟩ := pts i j
  have mov := dir.of_bounds e f (hr.trans d₂) (hgt.trans d₂) p hw
    (width.trans (mul_le_mul_of_nonneg_right d₂ p.le)) row col
  have s₀ : SaddleResponse.Size η L d ε :=
    ⟨hL,by linarith only [size,p,mul_pos ht p],hd,
      by linarith only [size,p,mul_pos ht p],eps⟩
  have sx : ((e.line.src i).val:ℝ) = (n-2*b.val:ℕ)*X R := (e.initial_val i).trans hi
  have sy : ((f.line.src j).val:ℝ) = (n-2*b.val:ℕ)*y := (f.initial_val j).trans hj
  exact cov s₀ cube (f.vertical hh j hj) sx sy (by positivity) low close
    (decay_le hL large hη kap p i j)
    (by linarith only [k,size,mul_pos ht p])
    (fun t => eb t.1) (fun t => fb t.2) mov

end SpinLattice

