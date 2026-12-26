import SpinBlend

noncomputable section
namespace SpinLattice.Cut
open QuantumCommon SpinGrouped Real GroupScales
set_option maxHeartbeats 2300000

variable {n m : ℕ} {p q c s L β C ε κ d r : ℝ}
  (e : Cut n p L) (f : Cut n q L)

structure Box (m : ℕ) (b : Block n) (c s κ ε β C d : ℝ) where
  a : Block m
  u : Bounds (n-2*b.val) (m-2*a.val) (e.count b) ⌊ε*d⌋₊
  v : Bounds (n-2*b.val) (m-2*a.val) (f.count b) ⌊ε*d⌋₊
  first : ⇑(e.point b) = u.line.src
  second : ⇑(f.point b) = v.line.src
  radius : ℝ
  dx : ℝ
  dy : ℝ
  positive : 0 < radius
  bound : spinUpper radius / spinLower radius ≤ C
  size : 1 ≤ radius*m
  margin : -log radius ≤ β*d
  inner : 2*radius ≤ (b.val:ℝ)/n
  outer : (b.val:ℝ)/n ≤ 1/2-radius
  target : a.val = ⌊(m:ℝ)*((b.val:ℝ)/n)⌋₊
  row : (u.stop:ℤ)-u.start = ⌊d*dx⌋
  col : (v.stop:ℤ)-v.start = ⌊d*dy⌋
  row_bound : 2*β + spinSlope p*(dx+ε) ≤ spinDiv ((b.val:ℝ)/n) p
  col_bound : 2*β + spinSlope q*(dy+ε) ≤ spinDiv ((b.val:ℝ)/n) q
  angles : ∀ i j, Region u.line v.line c s ε d (decay κ d n i j) i j

def Boxes (c s κ ε β C : ℝ) (m : ℕ) : Prop :=
  ∀ b, 0 < e.count b → 0 < f.count b → Nonempty (e.Box f m b c s κ ε β C ((n-m:ℕ):ℝ))

theorem height {b : Block n} (hn : 0 < n) (hr : 0 < r) (hu : (b.val:ℝ)/n ≤ 1/2-r) :
    0 < n-2*b.val := by
  have a := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hu
  have j : 2*(b.val:ℝ) < n := by nlinarith [(show 0 < (n:ℝ) by positivity)]
  exact Nat.sub_pos_of_lt (by exact_mod_cast j)

theorem panels (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hm : 0 < m) (hmn : m ≤ n) (hC : 0 ≤ C) (he : 0 < ε)
    (hd : 0 < ((n-m:ℕ):ℝ)) (hw : 0 < ⌊ε*((n-m:ℕ):ℝ)⌋₊)
    (g : e.Boxes f c s κ ε β C m) : e.Near f c s κ ε β C m := by
  intro b
  have y (k : ℕ) : 0 ≤ share β C ((n-m:ℕ):ℝ) k :=
    mul_nonneg (by positivity) (mul_nonneg hC (exp_pos _).le)
  by_cases x : 0 < e.count b ∧ 0 < f.count b
  · let _ : NeZero (e.count b) := ⟨x.1.ne'⟩
    let _ : NeZero (f.count b) := ⟨x.2.ne'⟩
    obtain ⟨A⟩ := g b x.1 x.2
    have lo := Bounds.round_interior b A.a A.positive hm hmn A.size A.inner A.outer A.target
    have hh := height (b:=b) (hm.trans_le hmn) A.positive A.outer
    have hk := height (b:=A.a) hm A.positive lo.2.2.2
    have w := Nat.floor_le (mul_pos he hd).le
    have z := Nat.cast_sub (R:=ℝ) hmn
    unfold corner
    rw [A.first,A.second]
    exact mixed_panel b A.a A.u.line A.v.line hh hk hd he hw A.angles
      (Bounds.rounded_matches b A.a A.u hp hp' A.positive hm hmn z A.bound A.size A.inner
        A.outer A.target A.row w A.row_bound A.margin)
      (Bounds.rounded_matches b A.a A.v hq hq' A.positive hm hmn z A.bound A.size A.inner
        A.outer A.target A.col w A.col_bound A.margin)
  · exact Or.inl ⟨fun i j => False.elim (x ⟨Fin.pos i,Fin.pos j⟩),y _,y _⟩

end SpinLattice.Cut
