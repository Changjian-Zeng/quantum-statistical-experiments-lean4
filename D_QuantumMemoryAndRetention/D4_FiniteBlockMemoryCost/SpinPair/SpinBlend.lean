import SpinJoin
import SaddleCells

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped ArcDifferential GroupDifference SegmentSupport
open scoped InnerProductSpace
set_option maxHeartbeats 1700000

variable {h k M N w : ℕ} (e : Line h k M w) (f : Line h k N w)
def Saddle (c s ε d gap : ℝ) (i : Fin M) (j : Fin N) : Prop :=
  ∃ δ θ B K T r, ∃ p : SaddleResponse.Data, SaddleResponse.Certified δ θ B K T ∧
    p.c = c ∧ p.s = s ∧ (h:ℝ) = p.H ∧ SaddleResponse.Scale δ B ε gap d p r ∧
    SaddleResponse.Corners δ K T p r k (leftMove e) (rightMove f)
      ((e.src i).val-1) ((f.src j).val-1) d w

def Region (c s ε d gap : ℝ) (i : Fin M) (j : Fin N) : Prop :=
  Geometry e f c s ε d gap i j ∨ Saddle e f c s ε d gap i j

theorem either_cell {ε d gap c s : ℝ} (hh : 0 < h) (hk : 0 < k) (hw : 0 < w)
    (i : Fin M) (j : Fin N) (g : Region e f c s ε d gap i j) :
    Nonempty (RatioGrid.Cell (law w) (ratio c s e f) i j d w ε gap) := by
  rcases g with g|g
  · exact instance_cell e f hh hk hw i j g
  let _ : NeZero w := ⟨hw.ne'⟩
  obtain ⟨_,_,_,_,_,r,p,C,rfl,rfl,he,t,o⟩ := g
  exact ⟨C.grid t (by exact_mod_cast hw) o (samples e f (r:=p.node r) hh hk he i j)⟩

variable {m n M N : ℕ} [NeZero M] [NeZero N] {c s p q κ ε T z t d : ℝ}
  (b : Fin (n/2+1)) (a : Fin (m/2+1))


theorem mixed_panel
    (e : Line (n-2*b.val) (m-2*a.val) M ⌊ε*d⌋₊)
    (f : Line (n-2*b.val) (m-2*a.val) N ⌊ε*d⌋₊)
    (hh : 0 < n-2*b.val) (hk : 0 < m-2*a.val)
    (hd : 0 < d) (he : 0 < ε) (hw : 0 < ⌊ε*d⌋₊)
    (g : ∀ i j, Region e f c s ε d (decay κ d T i j) i j)
    (l : Matches p z ⌊ε*d⌋₊ (weight p ∘ (place b ∘ e.src)) (place a ∘ e.dst))
    (r : Matches q t ⌊ε*d⌋₊ (weight q ∘ (place b ∘ f.src)) (place a ∘ f.dst)) :
    Panel p q c s κ ε T d z t m (weight p ∘ (place b ∘ e.src)) (weight q ∘ (place b ∘ f.src))
      (fun i j => spinTurn c s n (place b (e.src i)) (place b (f.src j))) := by
  let _ : NeZero ⌊ε*d⌋₊ := ⟨hw.ne'⟩
  let grid := fun i j => Classical.choice (either_cell e f hh hk hw i j (g i j))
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

end SpinLattice
