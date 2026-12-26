import PinRevSpanCover
import PinOrdLimitRange
import PinRevEqualPower

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

def paired {I : Type} (u v : I → ℂ) (a : I × I) := u a.1 * conj (v a.2)

def LocalTail (n : ℕ) (B : Sq D) (t ε : ℝ) (u : (Fin n → D) → ℂ) : Prop :=
  ∀ (U : Rot D) (i : D), (∑ a, if t < |(wordType a i : ℝ) - n * ((U.val * B * U.valᴴ) i i).re|
    then ‖(wordRep n U *ᵥ u) a‖^2 else 0) ≤ ε

def gain (n : ℕ) (B : Sq D) (H s : ℝ) :=
  exp (H * n * s) • massPower (tensorPowerMat B n) s

structure Compression (n : ℕ) (H β : ℝ) (Q : Sq (Fin n → D)) : Prop where
  herm : Q.IsHermitian
  idem : Q * Q = Q
  inv : ∀ A : Sq D, Commute Q (tensorPowerMat A n)
  bound : ∀ R : Sq D, IsQuantumState R →
    Q * tensorPowerMat R n * Q ≤ exp ((-H + β) * n) • (1:Sq (Fin n → D))

structure Window (n : ℕ) (t : ℝ)
    (V : Sq ((Fin n → D) × (Fin n → D))) : Prop extends Centered (pairRep n) V where
  band : ∀ (U : Rot D) (i : D) (a b : (Fin n → D) × (Fin n → D)),
    3*t < |(wordType a.1 i : ℝ) - wordType a.2 i| → (pairRep n U * V) a b = 0

def SmallLoss (n : ℕ) (B : Sq D) (H s c : ℝ)
    (Q : Sq (Fin n → D)) (V : Sq ((Fin n → D) × (Fin n → D))) : Prop :=
  ∀ u v : (Fin n → D) → ℂ, (star u ⬝ᵥ u).re = 1 → (star v ⬝ᵥ v).re = 1 →
    let x := paired ((gain n B H s * Q) *ᵥ u) ((gain n B H s * Q) *ᵥ v)
    (star x ⬝ᵥ (1-V) *ᵥ x).re ≤ exp (-c * n)

def WindowClaim (B : Sq D) (H s δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    ∀ Q : Sq (Fin n → D), Compression n H β Q →
      ∃ V, Window n (δ * n) V ∧ SmallLoss n B H s c Q V

end PinRev
#print axioms PinRev.paired
#print axioms PinRev.LocalTail
#print axioms PinRev.gain
#print axioms PinRev.Compression
#print axioms PinRev.Window
#print axioms PinRev.SmallLoss
#print axioms PinRev.WindowClaim