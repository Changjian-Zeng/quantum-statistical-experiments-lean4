import QuantumCommon.EdgeJoint
import QuantumCommon.SingularPairJoint
import QuantumCommon.MaskPartitionInterval
import QuantumCommon.RootGeometry

/-! The exact possible joint roots, given only the individual roots.
All products on the two sides of a partition include the empty product. -/
noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory Finset
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def rootCut (x : ι → ℝ) (S : Finset ι) : ℝ :=
  min (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i)

def rootCeiling (x : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty (rootCut x)

theorem root_cut_max (x : ι → ℝ) :
    ∃ S : Finset ι, rootCeiling x = rootCut x S := by
  obtain ⟨S,_,h⟩ := exists_mem_eq_sup' univ_nonempty (rootCut x)
  exact ⟨S,h⟩

theorem joint_bounds (A B : (i : ι) → Sq (I i))
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    {z : ℝ} (hz : IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) ''
      Set.Icc (0:ℝ) 1) z) :
    z ∈ Set.Icc (∏ i, commonRoot (A i) (B i))
      (rootCeiling fun i => commonRoot (A i) (B i)) := by
  constructor
  · obtain ⟨s,hs,rfl⟩ := hz.1
    exact prod_le_prod₀ (fun i _ => psd_root_nn (ha i).1 (hb i).1)
      (fun i _ => (profile_min (ha i).1 (hb i).1).2 ⟨s,hs,rfl⟩)
  · obtain ⟨S,s,hs,hu⟩ := joint_upper A B ha hb
    exact ((hz.2 ⟨s,hs,rfl⟩).trans hu).trans
      (le_sup' (rootCut fun i => commonRoot (A i) (B i)) (mem_univ S))

theorem joint_range_iff (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    (∃ A B : ι → Sq (Fin 3), (∀ i, IsQuantumState (A i)) ∧
      (∀ i, IsQuantumState (B i)) ∧ (∀ i, commonRoot (A i) (B i) = x i) ∧
      IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc 0 1) z)
      ↔ z ∈ Set.Icc (∏ i, x i) (rootCeiling x) := by
  constructor
  · rintro ⟨A,B,ha,hb,he,hz⟩
    have h := joint_bounds (I:=fun _ => Fin 3) A B ha hb hz
    simpa only [he] using h
  · obtain ⟨S,hs⟩ := root_cut_max x
    exact fun hz => partition_interval x hx S hz.1 (hz.2.trans_eq hs)

theorem joint_tensor_range (A B : (i : ι) → Sq (I i))
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (C D : Sq J),
      IsQuantumState C ∧ IsQuantumState D ∧
      Fintype.card J = (∏ i, Fintype.card (I i)) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile C D s =
        ∏ i, commonProfile (A i) (B i) s) ∧
      commonRoot C D ∈ Set.Icc (∏ i, commonRoot (A i) (B i))
        (rootCeiling fun i => commonRoot (A i) (B i)) := by
  obtain ⟨J,f,d,C,D,hc,hd,hj,he⟩ := joint_tensor_finset A B ha hb univ
  refine ⟨J,f,d,C,D,hc,hd,hj,he,joint_bounds A B ha hb ?_⟩
  rw [← Set.image_congr he]
  exact profile_min hc.1 hd.1

end QuantumCommon
