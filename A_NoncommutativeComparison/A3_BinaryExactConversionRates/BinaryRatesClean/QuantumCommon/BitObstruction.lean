import QuantumCommon.EdgeExample
import QuantumCommon.CrossCodec
import QuantumCommon.RootGeometry

/-! A reversible relabeling of the hypotheses preserves the whole
sequence of unweighted common masses but destroys all positive output. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1000000

theorem reverse_mass {I : Type} [Fintype I] (A B : Sq I) (n : ℕ) :
    maximalMass A B n = maximalMass B A n := by
  unfold maximalMass
  congr 1
  ext x
  constructor <;> rintro ⟨Z,hz,ha,hb,e⟩ <;> exact ⟨Z,hz,hb,ha,e⟩

theorem bit_profiles (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile edgeA edgeB s = edgeP s ∧ commonProfile edgeB edgeA s = edgeQ s :=
  ⟨profile_eq isUnit_one edgeX_nn edgeY_nn edgeA_eq edgeB_eq hs,
    profile_eq isUnit_one edgeY_nn edgeX_nn edgeB_eq edgeA_eq hs⟩

theorem bit_gain :
    commonRoot edgeA edgeB = 1/2 ∧ commonRoot edgeB edgeA = 1/2 ∧
    commonRoot (edgeA ⊗ₖ edgeB) (edgeB ⊗ₖ edgeA) = 1/2 := by
  obtain ⟨ha,_⟩ := edgeA_state
  obtain ⟨hb,_⟩ := edgeB_state
  refine ⟨(profile_min ha hb).unique ?_,(profile_min hb ha).unique ?_,
    (profile_min (ha.kronecker hb) (hb.kronecker ha)).unique ?_⟩
  · refine ⟨⟨0,⟨le_rfl,zero_le_one⟩,
      (bit_profiles 0 ⟨le_rfl,zero_le_one⟩).1.trans edgeP_zero⟩,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    rw [(bit_profiles s hs).1]
    exact edgeP_min hs
  · refine ⟨⟨1,⟨zero_le_one,le_rfl⟩,
      (bit_profiles 1 ⟨zero_le_one,le_rfl⟩).2.trans edgeQ_one⟩,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    rw [(bit_profiles s hs).2]
    exact edgeQ_min hs
  · have e (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
        commonProfile (edgeA ⊗ₖ edgeB) (edgeB ⊗ₖ edgeA) s = 1/2 := by
      rw [profile_tensor ha hb hb ha hs,(bit_profiles s hs).1,(bit_profiles s hs).2,edgePQ]
    refine ⟨⟨0,⟨le_rfl,zero_le_one⟩,e 0 ⟨le_rfl,zero_le_one⟩⟩,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (e s hs).ge

theorem bit_obstruction :
    (∀ n, maximalMass edgeA edgeB n = maximalMass edgeB edgeA n) ∧
    ∀ n m : ℕ, 0 < m →
      ¬ sharedBlocks (binaryRows edgeA edgeB) (binaryRows edgeB edgeA) n m ∧
      ¬ sharedBlocks (binaryRows edgeB edgeA) (binaryRows edgeA edgeB) n m := by
  refine ⟨reverse_mass edgeA edgeB,fun n m hm => ?_⟩
  have hlt : (1/2:ℝ)^m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hm.ne'
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hp : edgeP 1 = 1 := by rw [edgeP_eval,one_mul,Real.exp_log (by norm_num)]; norm_num
  have hq : edgeQ 0 = 1 := by simp [edgeQ_eval]
  constructor
  · intro h
    have e := shared_profile_order_all edgeA_state edgeB_state edgeB_state edgeA_state h 1 h₁
    rw [(bit_profiles 1 h₁).1,(bit_profiles 1 h₁).2,hp,edgeQ_one,one_pow] at e
    exact hlt.not_ge e
  · intro h
    have e := shared_profile_order_all edgeB_state edgeA_state edgeA_state edgeB_state h 0 h₀
    rw [(bit_profiles 0 h₀).1,(bit_profiles 0 h₀).2,hq,edgeP_zero,one_pow] at e
    exact hlt.not_ge e

end QuantumCommon
