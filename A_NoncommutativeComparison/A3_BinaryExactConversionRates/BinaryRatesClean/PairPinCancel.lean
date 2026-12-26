import PairPinOrbit

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon QCert BlockDiagMemory JointLift Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 1750000

variable {D O F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype O] [DecidableEq O] {X : Sq D} {Y : Sq O} {W : Sq F}
  {Φ : CPTPMap (D ⊕ F) (O ⊕ F)}

theorem output_vanish (Φ : CPTPMap (D ⊕ F) (O ⊕ F)) (p : W.PosSemidef) :
    Tendsto (fun n : ℕ => (splitU Φ).apply (((splitV Φ).toLinearMap ^ n) W)) atTop (𝓝 0) := by
  let V := (splitV Φ).toLinearMap
  let v (n : ℕ) := ((V ^ n) W).trace.re
  have hp (n : ℕ) : ((V ^ n) W).PosSemidef :=
    orbit_pos p (fun _ h => (splitV Φ).apply_posSemidef h) n
  have he (n : ℕ) : ((splitU Φ).apply ((V ^ n) W)).trace.re = v n - v (n+1) := by
    apply eq_sub_of_add_eq
    unfold v
    rw [pow_succ',mul_apply_eq_comp, ← Complex.add_re]
    exact congrArg Complex.re (split_trace_right Φ _)
  have hv : Antitone v := by
    apply antitone_nat_of_succ_le
    intro n
    rw [← sub_nonneg, ← he]
    exact (Complex.nonneg_iff.mp ((splitU Φ).apply_posSemidef (hp n)).trace_nonneg).1
  have lb : BddBelow (Set.range v) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (Complex.nonneg_iff.mp (hp n).trace_nonneg).1
  have lim := tendsto_atTop_ciInf hv lb
  apply psd_trace_vanish (fun n => (splitU Φ).apply_posSemidef (hp n))
  simpa only [V,he,sub_self] using lim.sub ((tendsto_add_atTop_iff_nat 1).mpr lim)

theorem output_fixed {B : Sq F} (p : W.PosSemidef) (q : B.PosSemidef)
    (e : (splitV Φ).apply (W - B) = W - B) : (splitU Φ).apply W = (splitU Φ).apply B := by
  let V := (splitV Φ).toLinearMap
  have hm (n : ℕ) : (V ^ n) (W - B) = W - B := by
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih]; exact e
  have lim := (output_vanish Φ p).sub (output_vanish Φ q)
  rw [sub_zero] at lim
  change Tendsto (fun n : ℕ =>
    (splitU Φ).toLinearMap ((V ^ n) W) - (splitU Φ).toLinearMap ((V ^ n) B)) _ _ at lim
  simp only [← map_sub,hm] at lim
  have z := tendsto_nhds_unique tendsto_const_nhds lim
  rw [map_sub] at z
  exact sub_eq_zero.mp z

theorem solve_output {T : CPMap D F} (sol : Solves Φ T)
    {Ψ : CPTPMap D O}
    (out : ∀ A, Ψ.apply A = (splitL Φ).apply A + (splitU Φ).apply (T.apply A))
    (p : X.PosSemidef) (q : W.PosSemidef)
    (h : Φ.apply (fromBlocks X 0 0 W) = fromBlocks Y 0 0 W) :
    Ψ.apply X = Y := by
  obtain ⟨left,right⟩ := split_action Φ X W
  rw [h,toBlocks_fromBlocks₁₁] at left
  rw [h,toBlocks_fromBlocks₂₂] at right
  have e : (splitV Φ).toLinearMap (W - T.apply X) = W - T.apply X := by
    rw [map_sub]
    exact (congrArg₂ (· - ·) right (sol X) |>.trans (add_sub_add_left_eq_sub _ _ _)).symm
  rw [out, ← output_fixed q (T.apply_posSemidef p) e]
  exact left.symm

open JointGrid (Packet)
theorem pair_cancel {X Y W : Packet (Fin 2)}
    (h : Exact (X.sum W).val (Y.sum W).val) : Exact X.val Y.val := by
  obtain ⟨Φ,u⟩ := h
  let Γ : CPTPMap (X.D ⊕ W.D) (Y.D ⊕ W.D) := Φ
  have e : ∀ i, Γ.apply (fromBlocks (X.val i) 0 0 (W.val i)) =
      fromBlocks (Y.val i) 0 0 (W.val i) := u
  have a := (split_action Γ (X.val 0) (W.val 0)).2
  rw [e,toBlocks_fromBlocks₂₂] at a
  obtain ⟨T,t⟩ := cp_solution (X.hp 0) (W.hp 0).posSemidef a
  obtain ⟨Ψ,s⟩ := channel_of_map Γ t
  exact ⟨Ψ,fun i => solve_output t s (X.hp i).posSemidef (W.hp i).posSemidef (e i)⟩

theorem rel_cancel {x y z : Space} (h : Rel (x + z) (y + z)) : Rel x y := by
  obtain ⟨X,rfl⟩ := tag_surj x
  obtain ⟨Y,rfl⟩ := tag_surj y
  obtain ⟨Z,rfl⟩ := tag_surj z
  exact pair_cancel (X:=X) (Y:=Y) (W:=Z) h

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.output_vanish
#print axioms PinnedRates.Faithful.output_fixed
#print axioms PinnedRates.Faithful.solve_output
#print axioms PinnedRates.Faithful.pair_cancel
#print axioms PinnedRates.Faithful.rel_cancel