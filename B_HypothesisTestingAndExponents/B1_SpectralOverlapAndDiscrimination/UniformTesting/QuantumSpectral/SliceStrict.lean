import QuantumSpectral.SliceFinitePSD
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

theorem split_loss_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    {q : ℝ} (hp : 0 < t) (ht : t < q)
    (h : BoundedSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t) :
    LossBound S R d r q := by
  obtain ⟨C,hC,f⟩ := radial_decompose (root_compact_psd d ks hs)
    (root_compact_psd r kr hr) h hp ht
  refine ⟨4*C^2,by positivity,2*m^2,fun n _ => ?_⟩
  refine (polynomial_upper_psd ns nr hs hr (f n)).trans_eq ?_
  rw [overhead,mul_pow,← pow_mul,Nat.mul_comm n 2]
  ring

theorem loss_split_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (hc : 0 < c) (ht : c < t) (h : LossBound S R d r c) :
    BoundedSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t := by
  obtain ⟨K,_,s,g⟩ := (finite_control_psd ks kr ns nr hs hr d r hc).1.mp h
  exact ⟨_,g t ht⟩

theorem strict_split_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r c : ℝ) :
    (∃ q : ℝ, 0 < q ∧ q < c ∧ LossBound S R d r q) ↔
      ∃ t : ℝ, 0 < t ∧ t < c ∧
        BoundedSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t := by
  constructor
  · rintro ⟨q,p,hq,h⟩
    obtain ⟨t,l,u⟩ := exists_between hq
    exact ⟨t,p.trans l,u,loss_split_psd ks kr ns nr hs hr p l h⟩
  rintro ⟨t,p,ht,h⟩
  obtain ⟨q,l,u⟩ := exists_between ht
  exact ⟨q,p.trans l,u,split_loss_psd ks kr ns nr hs hr p l h⟩

theorem series_summable {B : ℝ} (hc : 0 < c) (ht : c < t) (hb : 0 < B) (k : ℕ) :
    Summable (fun n : ℕ => B*((n:ℝ)+1)^k*c^n/t^n) := by
  have hp := hc.trans ht
  apply summable_of_sum_range_le (fun n => by positivity)
    (c:=B*(((k:ℝ)+1)/(1-c/t))^(k+1))
  intro n
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ n)) (fun i _ _ => by positivity))
    (sliceSeries_bound k hc ht hb n)

end QuantumSpectral

#print axioms QuantumSpectral.split_loss_psd
#print axioms QuantumSpectral.loss_split_psd
#print axioms QuantumSpectral.strict_split_psd
#print axioms QuantumSpectral.series_summable
