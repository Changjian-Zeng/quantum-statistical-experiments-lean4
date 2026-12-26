import SpinCells
import SpinLines

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped ArcDifferential GroupDifference SegmentSupport
open scoped InnerProductSpace
set_option maxHeartbeats 1700000

variable {m n M N : ℕ} [NeZero M] [NeZero N] {c s p q κ ε T z t d : ℝ}
  (b : Fin (n/2+1)) (a : Fin (m/2+1))

def decay (κ d T : ℝ) (i : Fin M) (j : Fin N) :=
  κ*d*Real.sqrt (T^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/T)

theorem panel
    (e : Line (n-2*b.val) (m-2*a.val) M ⌊ε*d⌋₊)
    (f : Line (n-2*b.val) (m-2*a.val) N ⌊ε*d⌋₊)
    (hh : 0 < n-2*b.val) (hk : 0 < m-2*a.val)
    (hd : 0 < d) (he : 0 < ε) (hw : 0 < ⌊ε*d⌋₊)
    (g : ∀ i j, Geometry e f c s ε d (decay κ d T i j) i j)
    (l : Matches p z ⌊ε*d⌋₊ (weight p ∘ (place b ∘ e.src)) (place a ∘ e.dst))
    (r : Matches q t ⌊ε*d⌋₊ (weight q ∘ (place b ∘ f.src)) (place a ∘ f.dst)) :
    Panel p q c s κ ε T d z t m (weight p ∘ (place b ∘ e.src)) (weight q ∘ (place b ∘ f.src))
      (fun i j => spinTurn c s n (place b (e.src i)) (place b (f.src j))) := by
  let _ : NeZero ⌊ε*d⌋₊ := ⟨hw.ne'⟩
  let grid := fun i j => Classical.choice (instance_cell e f hh hk hw i j (g i j))
  refine Or.inr ⟨inferInstance,inferInstance,place a ∘ e.dst,place a ∘ f.dst,ratio c s e f,
    Draw ⌊ε*d⌋₊,inferInstance,law _,l,r,law_pos _,law_sum _,⟨grid⟩,?_,?_⟩
  · intro i j
    rw [mean_inner]
    apply Complex.ofReal_ne_zero.mpr
    intro h
    have h₁ := (RatioGrid.cell_profile (law_pos _) (law_sum _) hd
      (Nat.cast_pos.mpr hw) (Nat.floor_le (mul_pos he hd).le) (grid i j)).1
    simp [ratio,h] at h₁
  · intro i j
    rw [mean_inner,ratio,Complex.ofReal_div]
    exact congrArg (fun x : ℂ => x / (meanEntry c s e f i j : ℂ))
      (entry c s b (e.src i) (f.src j))

theorem interior_panel {β C r : ℝ}
    (e : Bounds (n-2*b.val) (m-2*a.val) M ⌊ε*d⌋₊)
    (f : Bounds (n-2*b.val) (m-2*a.val) N ⌊ε*d⌋₊)
    (hh : 0 < n-2*b.val) (hk : 0 < m-2*a.val)
    (hd : 0 < d) (he : 0 < ε) (hw : 0 < ⌊ε*d⌋₊)
    (g : ∀ i j, Geometry e.line f.line c s ε d (decay κ d T i j) i j)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hm : m ≤ n) (hC : spinUpper r / spinLower r ≤ C)
    (hb : 0 < b.val ∧ r ≤ (b.val:ℝ)/n ∧ (b.val:ℝ)/n ≤ 1/2-r)
    (ha : 0 < a.val ∧ r ≤ (a.val:ℝ)/m ∧ (a.val:ℝ)/m ≤ 1/2-r)
    (x : β*d + spinSlope p*⌊ε*d⌋₊ ≤ Bounds.gap b a e p)
    (y : β*d + spinSlope q*⌊ε*d⌋₊ ≤ Bounds.gap b a f q) :
    Panel p q c s κ ε T d (share β C d M) (share β C d N) m
      (weight p ∘ (place b ∘ e.line.src)) (weight q ∘ (place b ∘ f.line.src))
      (fun i j => spinTurn c s n (place b (e.line.src i)) (place b (f.line.src j))) :=
  panel b a e.line f.line hh hk hd he hw g
    (Bounds.line_matches b a e hp hp' hr hm hC hb ha x)
    (Bounds.line_matches b a f hq hq' hr hm hC hb ha y)

end SpinLattice
