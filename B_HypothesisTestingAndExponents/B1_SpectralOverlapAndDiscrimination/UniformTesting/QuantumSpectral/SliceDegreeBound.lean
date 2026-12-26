import QuantumSpectral.SliceAbsorb
import QuantumSpectral.SliceBridge
import QuantumSpectral.SliceSparse
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

def QuadraticSlices (A B : Set (Space m)) (c : ℝ) : Prop :=
  ∃ M : ℝ, c ≤ M ∧ (∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M) ∧
  ∃ K : ℝ, 0 < K ∧ ∃ s L : ℕ, 0 < L ∧ ∀ j : ℕ,
    let n := (2^j : ℕ)
    DegreeSplit A B (meshLevel c n 1) (K*((n:ℝ)+1)^s) ((c/M)^n) (capDegree L n)

def SparseSlices (A B : Set (Space m)) (c : ℝ) : Prop :=
  ∃ M : ℝ, c ≤ M ∧ (∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M) ∧
  ∃ K : ℝ, 0 < K ∧ ∃ s : ℕ, SparseSplit A B c M K s

theorem QuadraticSlices.sparse (h : QuadraticSlices S R c) : SparseSlices S R c := by
  obtain ⟨M,hm,top,K,hK,s,L,_,g⟩ := h
  refine ⟨M,hm,top,K,hK,s,fun j => ?_⟩
  obtain ⟨f,hf,l,r,ll,rr,_⟩ := g j
  exact ⟨f,hf,l,r,ll,rr⟩

theorem quadratic_of_decompositions {M B : ℝ} (hc : 0 < c) (hm : c ≤ M)
    (top : ∀ Z ∈ S ∪ R, ‖Z.trace‖ ≤ M) (hb : 0 < B) (k : ℕ)
    (h : ∀ n : ℕ, Decomposes S R n (B*((n:ℝ)+1)^k*c^n)) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, DegreeSplit S R (meshLevel c n 1)
      (((1+M/c)*B*((k:ℝ)+1)^(k+1)*2^(k+1))*((n:ℝ)+1)^(k+1))
      ((c/M)^n) (capDegree L n) := by
  obtain ⟨L,hL,hN⟩ := mesh_tail_quadratic hc hm hb k
  have hp := hc.trans_le hm
  refine ⟨L,hL,fun n => ?_⟩
  obtain ⟨e,_,eq,_⟩ := mesh_identities hc n
  have ht := hc.trans e
  have a := degreeSplit_of_decomposes ht hp.le top h (capDegree L n)
    (sliceSeries_bound k hc e hb _)
  apply a.relax _ (hN n)
  rw [show ((k:ℝ)+1)/(1-c/meshLevel c n 1) = ((k:ℝ)+1)*((n:ℝ)+2) by
    rw [← eq,mul_one_div]]
  have le := div_le_div_of_nonneg_left hp.le hc e.le
  calc
    _ ≤ (1+M/c)*(B*(((k:ℝ)+1)*(2*((n:ℝ)+1)))^(k+1)) := by
      gcongr
      linarith
    _ = _ := by rw [mul_pow,mul_pow]; ring

theorem quadratic_from_bounds (ks : IsCompact S) (kr : IsCompact R)
    (hc : 0 < c) {B : ℝ} (hb : 0 < B) (k : ℕ)
    (h : ∀ n : ℕ, Decomposes (leftDomain S) (rightDomain R) n (B*((n:ℝ)+1)^k*c^n)) :
    QuadraticSlices (leftDomain S) (rightDomain R) c := by
  obtain ⟨M,hm,top⟩ := slice_trace_bound ks kr
  have up (Z) (hz : Z ∈ leftDomain S ∪ rightDomain R) :=
    (top Z hz).trans (le_max_right c M)
  obtain ⟨L,hL,g⟩ := quadratic_of_decompositions hc (le_max_left c M) up hb k h
  exact ⟨max c M,le_max_left c M,up,_,by positivity,k+1,L,hL,fun j => g (2^j)⟩

theorem quadratic_iff_loss (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) (hc : 0 < c) :
    let A := leftDomain (rootAt d '' S)
    let B := rightDomain (rootAt r '' R)
    (LossBound S R d r c ↔ QuadraticSlices A B c) ∧
    (LossBound S R d r c ↔ SparseSlices A B c) := by
  have f : LossBound S R d r c →
      QuadraticSlices (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c := by
    intro h
    obtain ⟨K,hK,k,g⟩ := slice_back ks kr ns nr hs hr d r hc h
    exact quadratic_from_bounds (root_compact d ks hs) (root_compact r kr hr) hc hK k g
  have b : SparseSlices (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c →
      LossBound S R d r c := by
    rintro ⟨M,hm,top,K,hK,s,g⟩
    exact sparse_loss ns nr hs hr d r hc hm hK top g
  exact ⟨⟨f,fun h => b h.sparse⟩,⟨fun h => (f h).sparse,b⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.QuadraticSlices
#print axioms QuantumSpectral.SparseSlices
#print axioms QuantumSpectral.QuadraticSlices.sparse
#print axioms QuantumSpectral.quadratic_of_decompositions
#print axioms QuantumSpectral.quadratic_from_bounds
#print axioms QuantumSpectral.quadratic_iff_loss
