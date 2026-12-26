import FactorOrder
import JointAux

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {L D : Type} [Finite L] [Fintype D] [DecidableEq D] [Nonempty D]
    {M : L → Sq D} {w : L → ℝ}

theorem unit_factors (hw : OpenPowers w) (hp : ∀ i, (M i).PosDef) :
    ∃ t : ℝ, 0 < t ∧
      Across w (fun i => massPower (M i) (-w i/2)) (fun i => exp (-w i*t/2) • (1:Sq Unit)) ∧
      Across w (fun _ => (1:Sq Unit)) (fun i => exp (-w i*t/2) • massPower (M i) (-w i/2)) := by
  let j : D := Classical.choice ‹Nonempty D›
  let e : D ≃ Unit × D := (Equiv.punitProd D).symm
  let u := Equiv.refl Unit
  have cut (Z : Sq D) : ((1:Sq Unit) ⊗ₖ Z).submatrix e e = Z := by
    ext x y : 1
    change (1:Sq Unit) () () * Z x y = Z x y
    rw [Matrix.one_apply_eq,one_mul]
  have both : ∀ᶠ t : ℝ in atTop, ∀ i,
      Full (relabel e u (partialChannel Unit D)) (massPower (M i) (-w i/2)) (1:Sq Unit) (w i) t ∧
      Full (relabel u e (prep Unit j)) (1:Sq Unit) (massPower (M i) (-w i/2)) (w i) t := by
    apply eventually_all.mpr
    intro i
    obtain ⟨lo,hi,ne⟩ := hw i
    obtain ⟨S,d,_,p,st,hd,_,em,_⟩ := joint_spectrum (hp i) (hp i).posSemidef rfl
    let Z := binEval S (fun k => d k ^ (-w i/2))
    have ha : 0 < ((Zᴴ*Z) j j).re := prep_pos p hd (w i) j
    have a := (drop_full p st hd lo hi ne (1:Sq Unit)).move hi e u
    have b := (prep_full j ha hi ne (1:Sq Unit)).move hi u e
    rw [cut] at a b
    filter_upwards [eventually_ge_atTop (log (∑ k,d k)),
      eventually_ge_atTop (log ((Zᴴ*Z) j j).re / w i)] with t ht ht'
    rw [← em,mass_power p hd]
    exact ⟨a.mono ht,b.mono ht'⟩
  obtain ⟨t,ht,act⟩ := ((eventually_gt_atTop 0).and both).exists
  exact ⟨t,ht,⟨_,fun i => (full_scale (hw i).2.1).mpr (act i).1⟩,
    ⟨_,fun i => (full_scale (hw i).2.1).mpr (act i).2⟩⟩

end JointGrid
#print axioms JointGrid.unit_factors
