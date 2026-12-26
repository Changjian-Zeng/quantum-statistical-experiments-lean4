import FamilyOrder
import SymBounds
import SymRadius
import TypeBound
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
variable [Nonempty J] {s : J → L → ℝ} {r : J → ℝ} {k : J → ℕ}

theorem instrument_poly (h : Ordinary c g) (X : Packet L) (Y : J → Packet L)
    (U : ∀ j, Matrix (Y j).D X.D ℂ) (hs : ∀ j i, 0 < s j i)
    (hv : Covers g (∑ j, (U j)ᴴ * U j))
    (le : ∀ j i, U j * X.val i * (U j)ᴴ ≤ s j i • (Y j).val i)
    (hr : ∀ j, 0 ≤ r j)
    (up : ∀ j m, g (symPacket (Y j) m) ≤ ((m:ℝ)+1) ^ k j * (r j ^ (∑ i,c i))^m) (n : ℕ) :
    g (symPacket X n) ≤
      ((n:ℝ)+1)^((Fintype.card J:ℝ)*((∑ i, c i)+1)+(∑ j, (k j : ℝ))) *
      ((∑ j, weightFactor c (s j) * r j)^(∑ i, c i))^n := by
  let Z := fun t : ↥(typeSet J n) => piPacket (fun j => symPacket (Y j) (t.val j))
  refine type_order h hs hr n (symPacket X n) Z (fun t => familyMap U t)
    (family_cover U n hv) (fun t i => ?_) (fun t => ?_)
  · exact family_order (B:=fun j => (Y j).val i) (s:=fun j => s j i)
      (X.hp i) (fun j => le j i) t
  · rw [show Z t = piPacket (fun j => symPacket (Y j) (t.val j)) from rfl,pi_value h]
    exact sym_product_poly h hr up n t

theorem instrument_compare (h : Ordinary c g) (X : Packet L) (Y : J → Packet L)
    (U : ∀ j, Matrix (Y j).D X.D ℂ) (hs : ∀ j i, 0 < s j i)
    (hv : Covers g (∑ j, (U j)ᴴ * U j))
    (le : ∀ j i, U j * X.val i * (U j)ᴴ ≤ s j i • (Y j).val i)
    (hr : ∀ j, 0 ≤ r j)
    (up : ∀ j m, g (symPacket (Y j) m) ≤ ((m:ℝ)+1) ^ k j * (r j ^ (∑ i,c i))^m) :
    symRadius c g X ≤ ∑ j, weightFactor c (s j) * r j := by
  apply growth_rpow (a:=(Fintype.card J:ℝ)*((∑ i, c i)+1)+(∑ j, (k j : ℝ)))
    (sym_nonneg h X) (Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos c (hs j)).le (hr j))
    h.degree
  intro n hn
  exact ((sym_maximum h X).1.2 n hn).trans (instrument_poly h X Y U hs hv le hr up n)

end CongruentForms
#print axioms CongruentForms.instrument_poly
#print axioms CongruentForms.instrument_compare
