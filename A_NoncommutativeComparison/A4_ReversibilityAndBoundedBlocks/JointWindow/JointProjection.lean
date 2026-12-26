import JointOuter
import JointRowsPair
import JointPulseData
import JointDeficit

noncomputable section
namespace LieMemory
open Matrix NormedSpace MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d f h : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f} {a : Fin h}

def diagonalPart {k l : ℕ} (u : Fin k → Fin l) : Space l →L[ℂ] Space k :=
  LinearMap.toContinuousLinearMap {
    toFun A := A.submatrix u u
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def leftPart (d f : ℕ) : Space (d+f) →L[ℂ] Space d :=
  diagonalPart fun i => finSumFinEquiv (Sum.inl (β := Fin f) i)

def rightPart (d f : ℕ) : Space (d+f) →L[ℂ] Space f :=
  diagonalPart fun j => finSumFinEquiv (Sum.inr (α := Fin d) j)

theorem leftPart_join (A : Space d) (B : Space f) :
    leftPart d f (joinBlock A B) = A := by
  ext i j
  exact joinBlock_entry A B (Sum.inl i) (Sum.inl j)

theorem rightPart_join (A : Space d) (B : Space f) :
    rightPart d f (joinBlock A B) = B := by
  ext i j
  exact joinBlock_entry A B (Sum.inr i) (Sum.inr j)

theorem map_pulse {k : ℕ} {Z : Fin h → Space k} (R : PulseData Z a)
    (L : Space k →L[ℂ] Space d)
    (he : ∀ i t, L (siteVector Z a i (fun _ => 1) t) = siteVector X a i (fun _ => 1) t) :
    ∃ P : PulseData X a, P.K = R.K ∧ ∀ u, P.Z u = L (R.Z u) := by
  obtain ⟨M,hm⟩ := R.bounded
  refine ⟨{
    K := R.K
    Z := fun u => L (R.Z u)
    compact := R.compact
    measurable := L.continuous.measurable.comp R.measurable
    bounded := ⟨‖L‖ * M, fun u => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hm u) (norm_nonneg _))⟩
    outside := fun u hu => by rw [R.outside u hu,map_zero]
    legal := ?_
  },rfl,fun _ => rfl⟩
  intro u
  obtain ⟨i,s,hs,e⟩ := R.legal u
  exact ⟨i,s,hs,by rw [e,L.map_smul_of_tower,he]⟩

theorem leftPart_site (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (a i : Fin h) (u : ℝ) :
    leftPart d f (siteVector (pairedRows X Y) a i (fun _ => 1) u) =
      siteVector X a i (fun _ => 1) u := by
  rw [← joinBlock_siteVector hx hy,leftPart_join]

theorem rightPart_site (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (a i : Fin h) (u : ℝ) :
    rightPart d f (siteVector (pairedRows X Y) a i (fun _ => 1) u) =
      siteVector Y a i (fun _ => 1) u := by
  rw [← joinBlock_siteVector hx hy,rightPart_join]

theorem projected_pulses (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (R : PulseData (pairedRows X Y) a) :
    ∃ (P : PulseData X a) (Q : PulseData Y a),
      (∀ u, P.Z u = leftPart d f (R.Z u)) ∧ (∀ u, Q.Z u = rightPart d f (R.Z u)) ∧
      PairedPulse X Y a P.line Q.line ∧
      (∀ u, joinBlock (P.line.P u) (Q.line.P u) = R.line.P u) ∧
      joinBlock ((2:ℂ) • deriv (stripMatrix P.line.forward) 0)
        ((2:ℂ) • deriv (stripMatrix Q.line.forward) 0) =
        (2:ℂ) • deriv (stripMatrix R.line.forward) 0 := by
  obtain ⟨P,_,hp⟩ := map_pulse R _ (leftPart_site hx hy a)
  obtain ⟨Q,_,hq⟩ := map_pulse R _ (rightPart_site hx hy a)
  have sel (u : ℝ) : ∃ i : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1,
      P.Z u = s • siteVector X a i (fun _ => 1) u ∧
      Q.Z u = s • siteVector Y a i (fun _ => 1) u ∧
      R.Z u = s • siteVector (pairedRows X Y) a i (fun _ => 1) u := by
    obtain ⟨i,s,hs,e⟩ := R.legal u
    refine ⟨i,s,hs,?_,?_,e⟩
    · rw [hp,e,ContinuousLinearMap.map_smul_of_tower,leftPart_site hx hy]
    · rw [hq,e,ContinuousLinearMap.map_smul_of_tower,rightPart_site hx hy]
  have eq (u : ℝ) : joinBlock (P.line.P u) (Q.line.P u) = R.line.P u := by
    obtain ⟨i,s,_,l,r,t⟩ := sel u
    rw [P.line_eq,Q.line_eq,R.line_eq,l,r,t,joinBlock_exp,joinBlock_smul,joinBlock_siteVector hx hy]
  refine ⟨P,Q,hp,hq,⟨P,Q,P.line_eq,Q.line_eq,?_⟩,eq,?_⟩
  · intro u
    obtain ⟨i,s,hs,l,r,_⟩ := sel u
    exact ⟨i,s,hs,l,r⟩
  · exact joinBlock_doubledField (S := fun _ : Unit => P.line) (T := fun _ => Q.line)
      (U := fun _ => R.line) (fun _ => eq) ()

end LieMemory
