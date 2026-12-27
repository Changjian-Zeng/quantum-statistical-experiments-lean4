import CtBundle
import CtMartSample

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open scoped Classical

variable [Fintype D] [DecidableEq D] {k m : ℕ}
local notation "W" => Fin m → D
local notation "U" => Fin k → D
local notation "H" => Unit ⊕ Fin k

scoped notation "HeadOf" => (fun {D : Type} {m k : ℕ} (S : (Fin m → D) → Fin (k+1) ↪o Fin m)
    (w : Fin m → D) (j : Fin k) => w (S w (Fin.castSucc j)))
scoped notation "LastOf" => (fun {D : Type} {m k : ℕ} (S : (Fin m → D) → Fin (k+1) ↪o Fin m)
    (w : Fin m → D) => w (S w (Fin.last k)))

theorem routed_mass (q : D → ℝ) (A : Set D) (S : W → Fin (k+1) ↪o Fin m)
    (P : U → H → ℝ) (u : U) :
    (∑ a : H, ∑ w : W, ite (CutWord (HeadOf S w) (LastOf S w) a = u)
      ((ite (MainWord A k w) (P (HeadOf S w) a) 0) * law q m w) 0) =
      SlotMass (PickMass q A S) P u := by
  have eq (w : W) (v : U) (z : D) : w ∘ S w = Fin.snoc (α := fun _ => D) v z ↔
      HeadOf S w = v ∧ LastOf S w = z := by
    constructor
    · intro h
      exact ⟨funext fun j => by simpa using congrFun h j.castSucc,
        by simpa using congrFun h (Fin.last k)⟩
    rintro ⟨rfl,rfl⟩
    funext j
    refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
  refine sum_congr rfl fun a _ => ?_
  have sw (p : Prop) [Decidable p] (f : W → ℝ) :
      (if p then ∑ w, f w else 0) = ∑ w, if p then f w else 0 := by
    by_cases h : p <;> simp [h]
  simp only [sw, sum_mul,eq]
  simp only [sum_comm (γ := D) (α := W)]
  rw [sum_comm (γ := U) (α := W)]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (HeadOf S w)]
  · rw [sum_eq_single (LastOf S w)]
    · by_cases h : MainWord A k w <;> by_cases h' : CutWord (HeadOf S w) (LastOf S w) a = u <;>
        simp [h,h',mul_comm]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

end CentralTargetRates
