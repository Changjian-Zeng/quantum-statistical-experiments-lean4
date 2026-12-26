import SpinAverage

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped ArcDifferential AngleContact GroupDifference
set_option maxHeartbeats 1500000

variable {n m h k M N w : ℕ} (e : Line h k M w) (f : Line h k N w)
def leftMove (z : Draw w) := e.move z.1
def rightMove (z : Draw w) := f.move z.2

variable {r : Node} {c s : ℝ}
theorem sample (hh : 0 < h) (hk : 0 < k) (he : (h:ℝ) = r.H) (i : Fin M) (j : Fin N) :
    Sample (law w) r k (leftMove e) (rightMove f) (e.src i).val (f.src j).val
      (ratio r.c r.s e f i j) := by
  refine ⟨⟨h,(e.src i).val,_,hh,Nat.le_of_lt_succ (f.src j).isLt⟩, fun z =>
    ⟨k,(e.dst (here i z.1)).val,_,hk,Nat.le_of_lt_succ (f.dst (here j z.2)).isLt⟩, he,?_,rfl,
    fun z => ⟨rfl,e.translation i _,f.translation j _⟩,rfl⟩
  rfl

theorem samples (hh : 0 < h) (hk : 0 < k) (he : (h:ℝ) = r.H) (i : Fin M) (j : Fin N) :
    Samples (law w) r k (leftMove e) (rightMove f) ((e.src i).val-1) ((f.src j).val-1)
      (ratio r.c r.s e f) i j := by
  constructor
  · simp only [sub_add_cancel]
    exact sample e f hh hk he i j
  · intro l
    simp only [add_zero,sub_add_cancel,← e.descent i l,GroupDifference.pad,dite_eq_left l,dite_eq_left j.isLt]
    exact sample e f hh hk he ⟨_,l⟩ j
  · intro l
    simp only [add_zero,sub_add_cancel,← f.descent j l,GroupDifference.pad,dite_eq_left l,dite_eq_left i.isLt]
    exact sample e f hh hk he i ⟨_,l⟩
  · rintro ⟨l,u⟩
    simp only [add_zero,← e.descent i l,← f.descent j u,GroupDifference.pad,dite_eq_left l,dite_eq_left u]
    exact sample e f hh hk he ⟨_,l⟩ ⟨_,u⟩

def Geometry (c s ε d gap : ℝ) (i : Fin M) (j : Fin N) : Prop :=
  ∃ δ θ B K T, ∃ r : Node, Certified δ θ B K T ∧ r.c = c ∧ r.s = s ∧
    (h:ℝ) = r.H ∧ Scale δ B ε gap d r ∧
    Corners δ K T r k (leftMove e) (rightMove f)
      ((e.src i).val-1) ((f.src j).val-1) d w

theorem instance_cell {ε d gap : ℝ} (hh : 0 < h) (hk : 0 < k) (hw : 0 < w)
    (i : Fin M) (j : Fin N) (g : Geometry e f c s ε d gap i j) :
    Nonempty (RatioGrid.Cell (law w) (ratio c s e f) i j d w ε gap) := by
  let _ : NeZero w := ⟨hw.ne'⟩
  obtain ⟨_,_,_,_,_,r,C,rfl,rfl,he,t,a⟩ := g
  exact ⟨C.grid t (by exact_mod_cast hw) a (samples e f hh hk he i j)⟩

end SpinLattice
