import QuantumSpectral.SliceGrid
import QuantumSpectral.SliceReverse
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

def LossBound (S R : Set (Space m)) (d r c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
    blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)

def UniformSliceCost (A B : Set (Space m)) (c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, ∀ t : ℝ, c < t →
    SplitCost A B t (K * (1/(1-c/t))^s)

def SingleSliceCost (A B : Set (Space m)) (c : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ (∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M) ∧
    ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, ∀ n : ℕ, 0 < n →
      ApproxSplit A B (meshLevel c n 1) (K*((n:ℝ)+1)^s) ((meshLevel c n 2)^n/M^n)

theorem single_of_uniform (ks : IsCompact S) (kr : IsCompact R) (hc : 0 < c)
    (h : UniformSliceCost (leftDomain S) (rightDomain R) c) :
    SingleSliceCost (leftDomain S) (rightDomain R) c := by
  obtain ⟨M,hm,top⟩ := slice_trace_bound ks kr
  obtain ⟨K,hK,s,g⟩ := h
  refine ⟨M,hm,top,K*2^s,by positivity,s,fun n _ => ?_⟩
  obtain ⟨l,hq,e,_⟩ := mesh_identities hc n
  have hpos := hc.trans (l.trans hq)
  have h' := g _ l
  rw [e] at h'
  have a : K*((n:ℝ)+2)^s ≤ K*2^s*((n:ℝ)+1)^s := by
    rw [mul_assoc,← mul_pow]
    gcongr
    linarith
  exact (h'.mono a).2 _ (by positivity)

theorem split_to_loss (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    {K : ℝ} (s n : ℕ)
    (h : Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n
      (K*((n:ℝ)+1)^s*c^n)) :
    blockLoss S R d r n ≤ 4*K^2*((n:ℝ)+1)^(2*m^2+s*2)*c^(2*n) := by
  refine (polynomial_upper ns nr hs hr h).trans_eq ?_
  rw [overhead,pow_add,pow_mul,Nat.mul_comm 2 n,pow_mul]
  ring

theorem single_to_loss (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (hc : 0 < c)
    (h : SingleSliceCost (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c) :
    LossBound S R d r c := by
  obtain ⟨M,hm,top,K,hK,s,g⟩ := h
  refine ⟨4*((1+3*K)*Real.exp 2)^2,by positivity,2*m^2+(s+1)*2,fun n hn => ?_⟩
  obtain ⟨l,hq,_⟩ := mesh_identities hc n
  obtain ⟨f,hf,la,lb⟩ := split_at_degree (hc.trans l) hq (by positivity) hm top n (g n hn)
  have hle := mesh_product hc hK n s (le_refl (K*((n:ℝ)+1)^s))
  exact split_to_loss ns nr hs hr (s+1) n
    ⟨f,hf,fun z hz => (la z hz).trans hle,fun z hz => (lb z hz).trans hle⟩

theorem slice_equivalences (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) (hc : 0 < c) :
    let A := leftDomain (rootAt d '' S)
    let B := rightDomain (rootAt r '' R)
    (LossBound S R d r c ↔ UniformSliceCost A B c) ∧
    (LossBound S R d r c ↔ SingleSliceCost A B c) := by
  have a := slice_reverse ks kr ns nr hs hr d r hc
  have b := single_of_uniform (root_compact d ks hs) (root_compact r kr hr) hc
  have u := single_to_loss (d:=d) (r:=r) ns nr hs hr hc
  exact ⟨⟨a,fun h => u (b h)⟩,⟨fun h => b (a h),u⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.LossBound
#print axioms QuantumSpectral.UniformSliceCost
#print axioms QuantumSpectral.SingleSliceCost
#print axioms QuantumSpectral.single_of_uniform
#print axioms QuantumSpectral.split_to_loss
#print axioms QuantumSpectral.single_to_loss
#print axioms QuantumSpectral.slice_equivalences
