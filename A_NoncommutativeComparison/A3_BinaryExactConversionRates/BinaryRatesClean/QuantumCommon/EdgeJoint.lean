import QuantumCommon.EdgeMedian
import QuantumCommon.SingularPairConcave

/-! A sharp partition bound for simultaneous profiles of finitely many
quantum pairs. The state spaces may differ. No logarithm of a zero mass
is used. -/
namespace QuantumCommon
open QCert BlockDiagMemory Finset
open scoped ComplexOrder

private theorem edge_exp_cancel {ι : Type} (g : ι → ℝ) (hg : ∀ i, 0 < g i) (S : Finset ι) :
    Real.exp (-(∑ i ∈ S, -Real.log (g i))) = ∏ i ∈ S, g i := by
  rw [sum_neg_distrib,neg_neg,Real.exp_sum]
  exact prod_congr rfl fun i _ => Real.exp_log (hg i)

theorem joint_upper {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (A B : (i : ι) → Sq (I i))
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) :
    ∃ S : Finset ι, ∃ s ∈ Set.Icc (0:ℝ) 1,
      (∏ i, commonProfile (A i) (B i) s) ≤ min (∏ i ∈ S, commonRoot (A i) (B i))
        (∏ i ∈ Sᶜ, commonRoot (A i) (B i)) := by
  let x := fun i => commonRoot (A i) (B i)
  let p := fun i => commonProfile (A i) (B i)
  have hx (i : ι) : 0 ≤ x i := psd_root_nn (ha i).1 (hb i).1
  have hm (i : ι) : IsLeast (p i '' Set.Icc (0:ℝ) 1) (x i) :=
    profile_min (ha i).1 (hb i).1
  choose t ht he using (fun i => (hm i).1)
  by_cases hp : ∀ i, 0 < x i
  · let a := fun i => -Real.log (x i)
    let f := fun i s => -Real.log (p i s)
    have he' : ∀ i, f i (t i) = a i := fun i =>
      congrArg (fun y => -Real.log y) (he i)
    have ha' : ∀ i, 0 ≤ a i := fun i =>
      (profile_neglog_nn (ha i) (hb i) (ht i)).trans_eq (he' i)
    have hk := fun i => profile_peak (ha i) (hb i) (hp i) (ht i) (he i)
    obtain ⟨S,s,hs,hcut⟩ := peak_partition a t f ha' ht he'
      (fun i r hr => (hk i r hr).1) (fun i r hr => (hk i r hr).2)
    have hpos : ∀ i, 0 < p i s := fun i => (hp i).trans_le ((hm i).2 ⟨s,hs,rfl⟩)
    have bound (T : Finset ι) (h : ∑ i ∈ T, a i ≤ ∑ i, f i s) :
        (∏ i, p i s) ≤ ∏ i ∈ T, x i := by
      rw [← edge_exp_cancel _ hpos, ← edge_exp_cancel _ hp]
      exact Real.exp_le_exp.mpr (neg_le_neg h)
    exact ⟨S,s,hs,le_min (bound S (max_le_iff.mp hcut).1)
      (bound Sᶜ (max_le_iff.mp hcut).2)⟩
  · push Not at hp
    obtain ⟨j,hj⟩ := hp
    refine ⟨∅,t j,ht j,?_⟩
    have hz : p j (t j) = 0 := (he j).trans (le_antisymm hj (hx j))
    rw [prod_eq_zero (mem_univ j) hz]
    exact le_min (prod_nonneg fun i _ => hx i) (prod_nonneg fun i _ => hx i)

end QuantumCommon
