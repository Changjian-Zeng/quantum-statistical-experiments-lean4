import ListPair
import MatrixPrefix
import OrdinaryTop
import PoweredError

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {J : Type*} {M : I → ∀ W : Packet L, Sq W.D}

theorem uniform_value (r : Ordinary v g) (m : ∀ i, Compatible (M i)) (h : CommonPeak v g M)
    (W : J → Packet L) [Fintype J] (nw : ∀ j, Nonempty (W j).D) {δ : ℝ} (d : 0 < δ) :
    ∃ i, ∀ j, |log (g (W j)) - log (traceValue (M i) (∑ l,v l) (W j))| ≤
      2 * ((∑ l,v l) * δ) := by
  classical
  have rows (j : J) := @ordered_prefix L g v _ r (W j) (nw j)
  choose A x hA px _ tx rx using rows
  let K := (j : J) × Fin (Fintype.card (W j).D + 1)
  let Z : K → Packet L := fun p => A p.1 p.2.val
  have nz (p : K) : Nonempty (Z p).D :=
    (exterior_inhabited (hA p.1) _).mpr (Nat.le_of_lt_succ p.2.isLt)
  obtain ⟨i,b⟩ := uniform_logs (ordinary_top r)
    (fun i => compatible_top (m i)) h Z nz d
  refine ⟨i,fun j => ?_⟩
  have : Nonempty (W j).D := nw j
  have : Nonempty (Fin (Fintype.card (W j).D)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  obtain ⟨y,py,_,ty,ry⟩ := matrix_prefix (m i) (hA j) r.degree
  rw [← tx j,← ty]
  refine powered_error (px j) py r.degree (fun k _ => symRadius v g (A j k))
    (fun k _ => topValue (M i) 1 (A j k)) ?_ ?_ (rx j) ry ?_
  · exact fun k hk => (ordinary_top r).pos _ ((exterior_inhabited (hA j) k).mpr hk)
  · exact fun k hk => (compatible_top (m i)).pos _ ((exterior_inhabited (hA j) k).mpr hk)
  · exact fun k hk => b ⟨j,⟨k,Nat.lt_succ_of_le hk⟩⟩

theorem simultaneous (r : Ordinary v g) (m : ∀ i, Compatible (M i)) (h : CommonPeak v g M)
    (W : J → Packet L) [Fintype J] (nw : ∀ j, Nonempty (W j).D) {ε : ℝ} (e : 0 < ε) :
    ∃ i, ∀ j, |log (g (W j)) - log (traceValue (M i) (∑ l,v l) (W j))| < ε := by
  let q := ∑ l, v l
  have p : 0 < q := r.degree
  obtain ⟨i,a⟩ := uniform_value r m h W nw (show 0 < (ε/4)/q by positivity)
  refine ⟨i,fun j => (a j).trans_lt ?_⟩
  change 2 * (q * ((ε / 4) / q)) < ε
  rw [mul_div_cancel₀ _ p.ne']
  linarith

end ExteriorPowers
#print axioms ExteriorPowers.uniform_value
#print axioms ExteriorPowers.simultaneous
