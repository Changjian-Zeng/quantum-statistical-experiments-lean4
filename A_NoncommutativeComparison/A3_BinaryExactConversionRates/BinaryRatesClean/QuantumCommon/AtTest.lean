import QuantumCommon.AtJoint
import QuantumCommon.AtScale
import QuantumCommon.AtAngleMass
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D]

variable {I O H J : Type} [Fintype I] [Fintype O] [Fintype H] [Fintype J]
    [DecidableEq I] [DecidableEq H] [DecidableEq O] [Nonempty O] [Nonempty D]
    {Z s : Fin 2 → Sq I} {P : Fin 2 → D → Sq I} {E : D → Sq I} {v : Fin 2 → D → ℝ}
    {c : D → ℝ} {Y w : Fin 2 → Sq O} {Q : Fin 2 → J → Sq O}
    {F : J → Sq O} {b : Fin 2 → J → ℝ} {d : J → ℝ} {z : Fin 2 → H → ℂ}

def AtTest {D J : Type} (M p : ℝ) (L : ℕ) (δ : ℝ) (a : Fin 2 → D → ℝ)
    (c : D → ℝ) (b : Fin 2 → J → ℝ) (d : J → ℝ) : Prop :=
  ∀ g u v, AtMesh L u → AtMesh L v → ∃ j,
    2*atScale p (d j) + u*(atScale p (b 0 j)-atScale M (a 0 g)) +
      v*(atScale p (b 1 j)-atScale M (a 1 g)) ≤ 2*atScale M (c g)+δ

omit [DecidableEq D] in
theorem atTest_joint {L : ℕ} {p γ δ : ℝ} {B : Fin 2 → ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (h : AtAngleTags Z s P E v c) (k : AtAngleTags Y w Q F b d)
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (hz' : star (z 0) ⬝ᵥ z 1 = (exp (-(p*↑(L^2:ℕ))*γ/2):ℂ))
    (hp : 0 < p) (hl : 0 < L) (hb : ∀ i, 0 ≤ B i)
    (hb' : ∀ i j, atScale p ((F j).trace.re*b i j) ≤ B i)
    (hcost : δ + (B 0+B 1)/L + 2*log (Fintype.card D)/(p*↑(L^2:ℕ)) ≤ γ)
    (ht : AtTest (p*↑(L^2:ℕ)) p L δ
      (fun i g => (E g).trace.re*v i g) c (fun i j => (F j).trace.re*b i j) d) :
    JdTagged (fun i => vecProj (z i) ⊗ₖ Z i) (fcBlock Y (L^2)) := by
  have hk : (0:ℝ) < Fintype.card D := by positivity
  have hword (g : D) := atMesh_choose hl (hb 0) (hb 1) hp hk
    (h.mass hZ 0 g) (h.mass hZ 1 g) (h.cos g).1
    (a := fun j => (F j).trace.re*b 0 j) (b := fun j => (F j).trace.re*b 1 j)
    (c := d) (k.mass hY 0) (k.mass hY 1) (fun j => (k.cos j).1)
    (hb' 0) (hb' 1) (ht g) hcost
  choose f hf using hword
  exact atJoint hZ hY h k hz hz' (exp_pos _).le f hf

end QuantumCommon
