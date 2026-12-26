import DirectionalReturn.Reverse

noncomputable section
namespace DirectionalReturn
open Real Matrix SpectralReturn QuantumCommon FlagCriteria.Radius LatticeReturn BlockDiagMemory

theorem backward {C D : Step} {J : ℝ} (h : Contact C D J) (e : ℕ) (q : ℝ) :
    reverseBound (attach C e q) (attach D e q) := by
  let Z := fun (F : Step) (i : Fin 2) => (diagSpec F i).join (factors e q i)
  have id (F : Step) (i : Fin 2) : (Z F i).op = attach F e q i := by
    unfold Z
    rw [Spec.join_op,diag_op]
    rfl
  have ht := quarter_pos (factors e q 0) (factors e q 1) (mass_pos _ _
    (row_state e q 0) (row_state e q 1) (row_positive e q 0 1))
  refine inverse (Z C 0) (Z C 1) (Z D 0) (Z D 1) (id _ _) (id _ _) (id _ _) (id _ _) ?_ ?_ ?_
  · unfold Z
    rw [quarter_join,diag_value _ h.left]
    exact mul_pos (exp_pos _) ht
  · unfold Z
    rw [quarter_join,quarter_join,diag_value _ h.left,diag_value _ h.right]
    exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr
      (by linarith [h.below (1/4) (by norm_num) (by norm_num)])) ht
  exact quarter_le _ _ (by rw [id]; exact (full D e q 0).isQuantumState)
    (by rw [id]; exact (full D e q 1).isQuantumState)

end DirectionalReturn
