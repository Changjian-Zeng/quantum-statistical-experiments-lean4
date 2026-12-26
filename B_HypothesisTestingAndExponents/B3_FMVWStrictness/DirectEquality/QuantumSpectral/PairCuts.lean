import QuantumSpectral.OptimalLevel

noncomputable section
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {D : ℕ → ℕ}

def pairRate (A B : (n : ℕ) → Mat (Fin (D n))) (o : Bool) (r : ℝ) : EReal :=
  direct (fun n (_ : Unit) => A n) (fun n (_ : Unit) => B n) o r

theorem pair_lt (A B : (n : ℕ) → Mat (Fin (D n))) (o : Bool) (d r : ℝ) :
    (d : EReal) < pairRate A B o r ↔ Attains o d r A B := by
  rw [pairRate, direct_lt]
  simp [possible, Rows, Attains, Fits]

theorem cut_le {x y : EReal} (h : ∀ d : ℝ, (d : EReal) < x → (d : EReal) < y) : x ≤ y := by
  by_contra! bad
  obtain ⟨d,l,u⟩ := EReal.exists_between_coe_real bad
  exact (lt_asymm l (h d u))

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable (X : (n : ℕ) → I → Mat (Fin (D n))) (Y : (n : ℕ) → J → Mat (Fin (D n)))


theorem direct_mono (r : ℝ) : direct X Y false r ≤ direct X Y true r := by
  apply cut_le
  intro d hd
  rw [direct_lt] at hd ⊢
  obtain ⟨T,ht,u,hu,v,hv,h,k⟩ := hd
  exact ⟨T,ht,u,hu,v,hv,Filter.Eventually.frequently h,k⟩

theorem direct_pair_upper (o : Bool) (r : ℝ) :
    direct X Y o r ≤ ⨅ i, ⨅ j, pairRate (fun n => X n i) (fun n => Y n j) o r := by
  refine le_iInf fun i => le_iInf fun j => cut_le fun d h => ?_
  rw [direct_lt] at h
  rw [pair_lt]
  obtain ⟨T,ht,u,hu,v,hv,l,k⟩ := h
  exact ⟨T,ht,u,hu,v,hv,l.mono fun _ hn => hn i,k.mono fun _ hn => hn j⟩

end QuantumSpectral
