import StateJoin
import SplitValue
import SimpleState
import SplitInduction

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

theorem exists_state [Fintype L] (r : Ordinary v g) (X : Packet L) :
    ∃ W, Represents g X W := by
  refine packet_induction (fun D => ∃ W, Represents g D W)
    (fun D h => ⟨_,simple_state r h⟩) ?_ X
  rintro D E F p ⟨B,hb⟩ ⟨C,hc⟩
  exact ⟨_,joint_state p hb hc (p.value r)⟩

variable {A : Sq X.D} {B : Sq Y.D} {T : Matrix X.D Y.D ℂ}

theorem Represents.natural (a : Represents g X A) (b : Represents g Y B) (t : Links X Y T) :
    A * T = T * B := by
  let P (Z : Packet L) := ∀ S : Matrix Y.D Z.D ℂ, Links Y Z S →
    A * T * S = T * B * S
  suffices h : P Y by
    simpa only [Matrix.mul_one] using h 1 (fun i => by rw [Matrix.mul_one,Matrix.one_mul])
  refine packet_induction P ?_ ?_ Y
  · intro D hd S s
    rw [Matrix.mul_assoc,Matrix.mul_assoc,a.act D hd _ (t.comp s), b.act D hd _ s,
      Matrix.mul_smul]
  · intro D E F p x y S s
    apply pass_parts p (D:=X)
    · rw [Matrix.mul_assoc, Matrix.mul_assoc _ S]
      exact x _ (s.comp p.first)
    · rw [Matrix.mul_assoc, Matrix.mul_assoc _ S]
      exact y _ (s.comp p.second)

theorem Represents.unique {C : Sq X.D} (a : Represents g X A) (c : Represents g X C) :
    A = C := by
  simpa only [Matrix.mul_one,Matrix.one_mul] using
    a.natural c (T:=1) (fun _ => by rw [Matrix.one_mul,Matrix.mul_one])

theorem Represents.compress [Fintype L] (a : Represents g X A) (r : Ordinary v g)
    (t : Links X Y T) (h : Tᴴ * T = 1) : (A * (T * Tᴴ)).trace = (g Y : ℂ) := by
  obtain ⟨B,b⟩ := exists_state r Y
  rw [← Matrix.mul_assoc, a.natural b t,Matrix.trace_mul_cycle,h,Matrix.one_mul,b.tr]

end TraceStates
#print axioms TraceStates.exists_state
#print axioms TraceStates.Represents.natural
#print axioms TraceStates.Represents.unique
#print axioms TraceStates.Represents.compress
