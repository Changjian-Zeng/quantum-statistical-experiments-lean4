import QuantumCommon.WinJoint

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


theorem winJoint_width (w : WinJoint X Y n m c) : ∃ N, w.width N := by
  let f := fun i => (w.hA.1.1.eigenvalues i)⁻¹
  let g := fun j => (w.hB.1.1.eigenvalues j)⁻¹
  have hf : ∀ i, 0 ≤ f i := fun i => (inv_pos.mpr (w.hA.1.eigenvalues_pos i)).le
  have hg : ∀ j, 0 ≤ g j := fun j => (inv_pos.mpr (w.hB.1.eigenvalues_pos j)).le
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max (∑ i, f i) (∑ j, g j)) (by norm_num : (1:ℝ) < 2)
  refine ⟨N,fun i => ?_,fun j => ?_⟩
  · exact (Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans hN.le)
  · exact (Finset.single_le_sum (f := g) (fun j _ => hg j) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans hN.le)

theorem winJoint_auto (w : WinJoint X Y n m c) :
    ∃ p K : ℕ, (2:ℝ)^p < 16*c ∧ Nonempty (BinWitness X Y n m K (2^p * (w.dim:ℝ))) := by
  obtain ⟨p,hp,hp'⟩ := winMoment_shift w.scale
  obtain ⟨N,hw⟩ := winJoint_width w
  exact ⟨p,p+N,hp',winJoint_fixed w hp hw⟩

end QuantumCommon
