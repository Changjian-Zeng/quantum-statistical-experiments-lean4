import ArcCells
import SpinThresholds

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped ArcDifferential Matrix SegmentProjection SegmentSupport
open scoped InnerProductSpace
set_option maxHeartbeats 2200000

abbrev Pair (w : ℕ) := Fin w × Fin w
abbrev Draw (w : ℕ) := Pair w × Pair w
def law (w : ℕ) (_ : Draw w) := (((w:ℝ)^2)⁻¹)^2
def here {w M : ℕ} (i : Fin M) (x : Pair w) : ℤ := (i.val:ℤ)+x.2.val-x.1.val
theorem law_pos (w : ℕ) (x : Draw w) : 0 ≤ law w x := sq_nonneg _
theorem law_sum (w : ℕ) [NeZero w] : ∑ x, law w x = 1 := by
  have hw : (w:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne w
  simp [law,Draw,Pair]
  field_simp

structure Line (h k M w : ℕ) where
  src : Fin M → Fin (h+1)
  dst : ℤ → Fin (k+1)
  move : Pair w → ℝ
  descent : ∀ (i : Fin M) (l : i.val+1 < M),
    ((src ⟨i.val+1,l⟩).val:ℝ) = (src i).val - 1
  translation : ∀ i z, ((dst (here i z)).val:ℝ) = (src i).val + move z

abbrev H {n : ℕ} (b : Fin (n/2+1)) := n-2*b.val
variable {n m h k M N w : ℕ}
def place (b : Fin (n/2+1)) (i : Fin (n-2*b.val+1)) : spinSpace n := ⟨b,i⟩

theorem entry (c s : ℝ) (b : Fin (n/2+1)) (i j : Fin (n-2*b.val+1)) :
    spinTurn c s n (place b i) (place b j) =
    (AngleCircle.entry c s (n-2*b.val) i.val j.val : ℂ) := by
  rw [spinTurn,place,place,blockDiagonal'_apply_eq]
  rfl

def target (c s : ℝ) (e : Line h k M w) (f : Line h k N w)
    (i : Fin M) (j : Fin N) (z : Draw w) :=
  AngleCircle.entry c s k (e.dst (here i z.1)).val (f.dst (here j z.2)).val

def meanEntry (c s : ℝ) (e : Line h k M w) (f : Line h k N w) (i : Fin M) (j : Fin N) :=
  ∑ z : Draw w, law w z * target c s e f i j z

def ratio (c s : ℝ) (e : Line h k M w) (f : Line h k N w) (i : Fin M) (j : Fin N) :=
  AngleCircle.entry c s h (e.src i).val (f.src j).val / meanEntry c s e f i j

theorem mean_inner (c s : ℝ) (b : Fin (m/2+1))
    (e : Line h (m-2*b.val) M w) (f : Line h (m-2*b.val) N w) (i : Fin M) (j : Fin N) :
    ⟪weighted w (vector (1 : Spin m) ∘ (place b ∘ e.dst)) i,
      weighted w (vector (spinTurn c s m) ∘ (place b ∘ f.dst)) j⟫_ℂ =
    (meanEntry c s e f i j : ℂ) := by
  rw [weighted,weighted,kernel_sum,kernel_sum,inner_smul_left,inner_smul_right]
  simp only [sum_inner]
  simp only [inner_sum,Function.comp_apply,vector_inner,conjTranspose_one,
    Matrix.one_mul,entry,meanEntry,Complex.ofReal_sum,Complex.ofReal_mul,law,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,map_inv₀,map_pow,map_natCast,
    Fintype.sum_prod_type,target,here]
  simp only [pow_two,← Finset.mul_sum,mul_assoc]

end SpinLattice
