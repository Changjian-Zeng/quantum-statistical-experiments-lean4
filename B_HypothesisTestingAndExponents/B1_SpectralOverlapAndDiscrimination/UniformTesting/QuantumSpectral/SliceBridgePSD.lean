import QuantumSpectral.SlicePSD
import QuantumSpectral.SliceBridge

/-! The equivalence of polynomial loss and slice bounds survives singular states.
This does not identify either radius with an asymptotic rate for such families. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

theorem slice_reverse_half_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {k : ℕ}
    (loss : ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, c < t →
      SplitCost (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        t (B * (1/(1-c/t))^((k+1)/2+1)) := by
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have ka := left_compact (root_compact_psd d ks hs)
  have kb := right_compact (root_compact_psd r kr hr)
  obtain ⟨M,large⟩ := (((ka.union kb).image tr.cont).isBounded.exists_norm_le)
  have top (Z) (hz : Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R)) :
      ‖Z.trace‖ ≤ |M| := (large Z.trace ⟨Z,hz,rfl⟩).trans (le_abs_self M)
  have h := splitCost_of_envelope hc (abs_nonneg M) top
    (by positivity : 0 < max 1 (Real.sqrt C)) (slice_back_half_psd ks kr ns nr hs hr d r hc hC loss)
  exact ⟨_,by positivity,h⟩

theorem slice_reverse_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
    {c : ℝ} (hc : 0 < c)
    (loss : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∃ B : ℝ, 0 < B ∧ ∃ s : ℕ, ∀ t : ℝ, c < t →
      SplitCost (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        t (B * (1/(1-c/t))^s) := by
  obtain ⟨C,hC,k,hk⟩ := loss
  obtain ⟨B,hB,h⟩ := slice_reverse_half_psd ks kr ns nr hs hr d r hc hC hk
  exact ⟨B,hB,(k+1)/2+1,h⟩

theorem split_to_loss_psd (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    {K : ℝ} (s n : ℕ)
    (h : Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n
      (K*((n:ℝ)+1)^s*c^n)) :
    blockLoss S R d r n ≤ 4*K^2*((n:ℝ)+1)^(2*m^2+s*2)*c^(2*n) := by
  refine (polynomial_upper_psd ns nr hs hr h).trans_eq ?_
  rw [overhead,pow_add,pow_mul,Nat.mul_comm 2 n,pow_mul]
  ring

theorem single_to_loss_psd (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (hc : 0 < c)
    (h : SingleSliceCost (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c) :
    LossBound S R d r c := by
  obtain ⟨M,hm,top,K,hK,s,g⟩ := h
  refine ⟨4*((1+3*K)*Real.exp 2)^2,by positivity,2*m^2+(s+1)*2,fun n hn => ?_⟩
  obtain ⟨l,hq,_⟩ := mesh_identities hc n
  obtain ⟨f,hf,la,lb⟩ := split_at_degree (hc.trans l) hq (by positivity) hm top n (g n hn)
  have hle := mesh_product hc hK n s (le_refl (K*((n:ℝ)+1)^s))
  exact split_to_loss_psd ns nr hs hr (s+1) n
    ⟨f,hf,fun z hz => (la z hz).trans hle,fun z hz => (lb z hz).trans hle⟩

theorem slice_equivalences_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) (hc : 0 < c) :
    let A := leftDomain (rootAt d '' S)
    let B := rightDomain (rootAt r '' R)
    (LossBound S R d r c ↔ UniformSliceCost A B c) ∧
    (LossBound S R d r c ↔ SingleSliceCost A B c) := by
  have a := slice_reverse_psd ks kr ns nr hs hr d r hc
  have b := single_of_uniform (root_compact_psd d ks hs) (root_compact_psd r kr hr) hc
  have u := single_to_loss_psd (d:=d) (r:=r) ns nr hs hr hc
  exact ⟨⟨a,fun h => u (b h)⟩,⟨fun h => b (a h),u⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.slice_reverse_half_psd
#print axioms QuantumSpectral.slice_reverse_psd
#print axioms QuantumSpectral.split_to_loss_psd
#print axioms QuantumSpectral.single_to_loss_psd
#print axioms QuantumSpectral.slice_equivalences_psd
