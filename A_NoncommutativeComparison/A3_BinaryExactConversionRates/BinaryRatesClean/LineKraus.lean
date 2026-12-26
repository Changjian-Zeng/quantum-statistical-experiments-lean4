import MeetKraus

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G E : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def lineKraus (u : Charts Z) (v : Charts B) (K : E → Matrix G I ℂ) (i : Fin 2) (e : E) :
    Matrix (v.D i) (u.D i) ℂ := (v.A i)ᴴ * K e * u.A i

variable [Fintype E] {K : E → Matrix G I ℂ}

theorem line_kraus (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) :
    (∀ e, lineKraus u v K i e * u.J i = v.J i * meetKraus u v K e) ∧
    (∑ e, (lineKraus u v K i e)ᴴ * lineKraus u v K i e = 1) ∧
    (∑ e, lineKraus u v K i e * u.X i * (lineKraus u v K i e)ᴴ = v.X i) := by
  have lift (e : E) : v.A i * lineKraus u v K i e = K e * u.A i := by
    rw [lineKraus, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v.range_eq,
      Matrix.mul_assoc, kraus_support u v hz hy hb]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [lineKraus, Matrix.mul_assoc, u.factor, Matrix.mul_assoc,
      (meet_kraus u v hz hy hk hb).1 e, ← Matrix.mul_assoc, Charts.J]
  · calc
      _ = ∑ e, (K e * u.A i)ᴴ * (K e * u.A i) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← lift, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (v.A i)ᴴ,
          v.iso, Matrix.one_mul]
      _ = (u.A i)ᴴ * (∑ e, (K e)ᴴ * K e) * u.A i := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hk, Matrix.mul_one, u.iso]
  · change _ = (v.A i)ᴴ * B i * v.A i
    rw [← hb i, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [lineKraus, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← u.restore hz i]
    simp only [Matrix.mul_assoc]

theorem line_contract (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2) (e : E) :
    lineKraus u v K i e * (lineKraus u v K i e)ᴴ ≤ 1 ∧
    lineKraus u v K i e * u.X i * (lineKraus u v K i e)ᴴ ≤ v.X i := by
  obtain ⟨_, complete, image⟩ := line_kraus u v hz hy hk hb i
  have le : (lineKraus u v K i e)ᴴ * lineKraus u v K i e ≤ 1 := by
    rw [← complete]
    exact Finset.single_le_sum (fun a _ =>
      (Matrix.posSemidef_conjTranspose_mul_self (lineKraus u v K i a)).nonneg)
      (Finset.mem_univ e)
  constructor
  · have g := contraction_conjTranspose_mul_self (M := (lineKraus u v K i e)ᴴ)
      (by rw [conjTranspose_conjTranspose]; exact Matrix.le_iff.mp le)
    rw [conjTranspose_conjTranspose] at g
    exact Matrix.le_iff.mpr g
  · rw [← image]
    exact Finset.single_le_sum (fun a _ =>
      ((u.state hz i).1.mul_mul_conjTranspose_same (lineKraus u v K i a)).nonneg)
      (Finset.mem_univ e)

end ArcOrder
#print axioms ArcOrder.lineKraus
#print axioms ArcOrder.line_kraus
#print axioms ArcOrder.line_contract
