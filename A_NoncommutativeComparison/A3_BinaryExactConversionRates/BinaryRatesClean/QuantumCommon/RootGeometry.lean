import QuantumCommon.SingularPairBounds
import QuantumCommon.MaskStrict
import QuantumCommon.EdgeRegion
import QuantumCommon.EdgeFamily
import QuantumCommon.Subtrace

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}

theorem state_root_mem (ha : IsQuantumState A) (hb : IsQuantumState B) :
    commonRoot A B ∈ Set.Icc (0:ℝ) 1 :=
  ⟨psd_root_nn ha.1 hb.1, ((profile_min ha.1 hb.1).2
    ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩).trans (profile_le_one ha hb ⟨le_rfl,zero_le_one⟩)⟩

theorem psd_root_lt_one (ha : IsQuantumState A) (hb : IsQuantumState B) (hne : A ≠ B) :
    commonRoot A B < 1 := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha.1 hb.1
  obtain ⟨_,_,he,hmin,_⟩ := pair_root_formula hv h₁ h₂ ea eb
  exact he.trans_lt ((hmin _ (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)).trans_lt
    (mask_pressure_strict hv h₁ h₂ ea eb ha.2 hb.2 hne))

theorem psd_root_eq_one (ha : IsQuantumState A) (hb : IsQuantumState B) :
    commonRoot A B = 1 ↔ A = B := by
  refine ⟨fun h => Classical.byContradiction fun hn => (psd_root_lt_one ha hb hn).ne h, ?_⟩
  rintro rfl
  exact self_root ha.1 ha.2

theorem root_region_iff (x y z : ℝ) :
    (∃ A B C D : Sq (Fin 3), IsQuantumState A ∧ IsQuantumState B ∧
      IsQuantumState C ∧ IsQuantumState D ∧ commonRoot A B = x ∧ commonRoot C D = y ∧
      commonRoot (A ⊗ₖ C) (B ⊗ₖ D) = z) ↔
    x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ x*y ≤ z ∧ z ≤ min x y := by
  constructor
  · rintro ⟨A,B,C,D,ha,hb,hc,hd,rfl,rfl,rfl⟩
    exact ⟨state_root_mem ha hb,state_root_mem hc hd,(root_tensor_exact ha.1 hb.1 hc.1 hd.1).1,
      root_tensor_upper ha hb hc hd⟩
  · exact fun ⟨hx,hy,hl,hu⟩ => edge_region hx hy hl hu

theorem root_gap_attained :
    ∃ A B C D : Sq (Fin 3), IsQuantumState A ∧ IsQuantumState B ∧
      IsQuantumState C ∧ IsQuantumState D ∧
      commonRoot (A ⊗ₖ C) (B ⊗ₖ D) - commonRoot A B * commonRoot C D = 1/4 := by
  have h : (1/2:ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  obtain ⟨A,B,C,D,ha,hb,hc,hd,e,f,g⟩ :=
    edge_region (z:=1/2) h h (by norm_num) (by simp)
  exact ⟨A,B,C,D,ha,hb,hc,hd, by rw [e,f,g]; norm_num⟩

theorem root_gain_unbounded (k : ℝ) :
    ∃ A B C D : Sq (Fin 3), IsQuantumState A ∧ IsQuantumState B ∧
      IsQuantumState C ∧ IsQuantumState D ∧ 0 < commonRoot A B * commonRoot C D ∧
      k * (commonRoot A B * commonRoot C D) < commonRoot (A ⊗ₖ C) (B ⊗ₖ D) := by
  obtain ⟨x,hx,hy,hk⟩ := edge_unbounded k
  have h : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.le,hy.le⟩
  obtain ⟨A,B,C,D,ha,hb,hc,hd,e,f,g⟩ :=
    edge_region (z:=x) h h (mul_le_of_le_one_left hx.le hy.le) (by simp)
  refine ⟨A,B,C,D,ha,hb,hc,hd,?_⟩
  rw [e,f,g]
  exact ⟨mul_pos hx hx,hk⟩

end QuantumCommon
