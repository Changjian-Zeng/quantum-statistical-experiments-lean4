import QuantumSpectral.SymmetricEnergy
import QuantumSpectral.BlockFactor
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}

theorem energy_left {b : ℝ} (X : Space (m^n)) (hx : X ∈ symSubalg m n) (P : Space m)
    (h : ∀ Z ∈ ballLeft P, ‖evalWord n X Z‖ ≤ b) :
    (Xᴴ * matTensorPow (P*Pᴴ) n * X).trace.re ≤ overhead m n*b^2 := by
  let A := isUnitalStarSubalg_symSubalg m n
  have mem := A.mul_mem (A.star_mem (matTensorPow_mem_symSubalg P n)) hx
  have bound := symmetric_bound _ mem (b := b) (by
    intro U hu
    have k := h (P*U) ⟨U,hu,rfl⟩
    simpa only [evalWord,conjTranspose_mul,conjTranspose_conjTranspose,word_mul,
      Matrix.mul_assoc] using k)
  simpa only [sq,conjTranspose_mul,conjTranspose_conjTranspose,word_mul,← word_adj,
    Matrix.mul_assoc] using bound

theorem energy_right {b : ℝ} (Y : Space (m^n)) (hy : Y ∈ symSubalg m n) (Q : Space m)
    (h : ∀ Z ∈ ballRight Q, ‖evalWord n Y Z‖ ≤ b) :
    (Y * matTensorPow (Qᴴ*Q) n * Yᴴ).trace.re ≤ overhead m n*b^2 := by
  let A := isUnitalStarSubalg_symSubalg m n
  have mem := A.mul_mem hy (A.star_mem (matTensorPow_mem_symSubalg Q n))
  have bound := symmetric_bound _ mem (b := b) (by
    intro U hu
    have k := h (U*Q) ⟨U,hu,rfl⟩
    rw [evalWord, word_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle] at k
    rw [evalWord,conjTranspose_mul,conjTranspose_conjTranspose]
    exact k)
  rw [sq,Matrix.trace_mul_comm _ (Y * (matTensorPow Q n)ᴴ)] at bound
  simpa only [word_mul,conjTranspose_mul,conjTranspose_conjTranspose,← word_adj,
    Matrix.mul_assoc] using bound

def Decomposes (A B : Set (Space m)) (n : ℕ) (b : ℝ) : Prop :=
  ∃ f : Space m → ℂ, Homogeneous n f ∧
    (∀ Z ∈ A, ‖f Z‖ ≤ b) ∧ (∀ Z ∈ B, ‖Z.trace^n - f Z‖ ≤ b)

theorem from_polynomial {b : ℝ} (h : Decomposes (leftDomain S) (rightDomain R) n b) :
    Allows (leftWords S n) (rightWords R n) (4 * overhead m n*b^2) := by
  obtain ⟨f,hf,l,r⟩ := h
  obtain ⟨X,⟨hx,e⟩,_⟩ := symmetric_represent f hf
  let Y := 1-X
  have hy : Y ∈ symSubalg m n := (isUnitalStarSubalg_symSubalg m n).sub_mem
    (isUnitalStarSubalg_symSubalg m n).one_mem hx
  have eq : X + Y = 1 := by unfold Y; rw [add_comm,sub_add_cancel]
  rw [show 4 * overhead m n*b^2 = 2*(overhead m n*b^2+overhead m n*b^2) by ring]
  apply round_rows (positive_left S n) (positive_right R n) X Y eq
  · rintro _ ⟨P,hp,rfl⟩
    exact energy_left X hx P (fun Z hz => by
      rw [← e]; exact l Z (mem_iUnion₂.mpr ⟨P,hp,hz⟩))
  · rintro _ ⟨Q,hq,rfl⟩
    apply energy_right Y hy Q
    intro Z hz
    have k := r Z (mem_iUnion₂.mpr ⟨Q,hq,hz⟩)
    rw [e,← eval_total n eq,add_sub_cancel_left] at k
    exact k

theorem to_polynomial (ns : S.Nonempty) (nr : R.Nonempty)
    (h : Allows (leftWords S n) (rightWords R n) c) :
    Decomposes (leftDomain S) (rightDomain R) n (Real.sqrt c) := by
  obtain ⟨X,Y,e,l,r⟩ := to_rows (positive_left S n) (positive_right R n)
    (ns.image _) (nr.image _) h
  refine ⟨evalWord n X,(homogeneous_iff _).mpr ⟨X,fun _ => rfl⟩,?_,?_⟩
  · intro Z hz
    obtain ⟨P,hp,u⟩ := mem_iUnion₂.mp hz
    exact Real.le_sqrt_of_sq_le ((eval_left X P Z u).trans (l _ ⟨P,hp,rfl⟩))
  · intro Z hz
    obtain ⟨Q,hq,u⟩ := mem_iUnion₂.mp hz
    rw [← eval_total n e,add_sub_cancel_left]
    exact Real.le_sqrt_of_sq_le ((eval_right Y Q Z u).trans (r _ ⟨Q,hq,rfl⟩))

end QuantumSpectral
