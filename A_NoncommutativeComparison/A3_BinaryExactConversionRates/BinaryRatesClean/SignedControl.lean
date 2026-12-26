import SignedEstimate
import SignedLimit
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

variable {J : Type} [Fintype J]

def Steep (c : L → ℝ) (g : Packet L → ℝ) (d : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (u : I → ℝ), (∀ i, 0 < u i) →
    ∀ ε : ℝ, 0 < ε → ∃ (X : Packet L) (_ : Nonempty X.D) (T B : Sq X.D),
      T.PosSemidef ∧ (T+B).PosDef ∧
      envelope c g X T ≤ ε * envelope c g X (T+B) ∧
      ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        (T+(s/u i) • B).PosSemidef ∧
        envelope c g X (T+(s/u i) • B) ≤
          (u i ^ (-d) + ε) * envelope c g X (T+B)

variable [Nonempty J] [Nonempty Y.D] {d : ℝ}

theorem signed_control (h : Ordinary c g) (hd : 0 < d) (p : Steep c g d)
    (E : J → Sq Y.D) (σ a b : J → ℝ) (ps : ∀ i, (E i).PosSemidef)
    (hs : ∀ i, σ i = 1 ∨ σ i = -1) (sum : (∑ i, σ i • E i) = 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ea : ∀ i, envelope c g Y (E i) ≤ a i) (eb : ∀ i, E i ≤ b i • (1 : Sq Y.D)) :
    symRadius c g Y ≤ signedSum a b d ^ d := by
  apply signed_limit ha hb hd
  intro t ht eq
  let R := (1 : Sq Y.D) - ∑ i, t i • E i
  refine ⟨envelope c g Y R,fun ε he => ?_⟩
  obtain ⟨W,ne,T,B,pt,pb,z,l⟩ := p J t ht ε he
  have u := fun i => l i (σ i) (hs i)
  have e := signed_estimate (X:=W) (Y:=Y) (B:=B) (x:=1) h pt ps ht sum
    (signed_remainder ht eb eq.le) (by simpa using pb)
    (fun i => by rw [mul_one]; exact (u i).1)
  simp only [one_smul,mul_one] at e
  let w := envelope c g W (T+B)
  have wp : 0 < w := envelope_pos (X:=W) h pb
  apply (mul_le_mul_iff_right₀ wp).mp
  rw [mul_add,Finset.mul_sum]
  refine e.trans (add_le_add (Finset.sum_le_sum (fun i _ => ?_)) ?_)
  · rw [mul_left_comm w,← mul_assoc w,mul_comm w]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (u i).2 (ea i) (envelope_nonneg h Y _)
        (mul_nonneg (add_nonneg (rpow_nonneg (ht i).le _) he.le) wp.le)) (ht i).le
  · rw [← mul_assoc w,mul_comm w]
    exact mul_le_mul_of_nonneg_right z (envelope_nonneg h Y R)

end RayForms
#print axioms RayForms.Steep
#print axioms RayForms.signed_control
