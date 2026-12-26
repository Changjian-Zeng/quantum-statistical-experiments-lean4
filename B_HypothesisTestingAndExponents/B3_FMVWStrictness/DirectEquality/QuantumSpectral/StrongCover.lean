import QuantumSpectral.ReadoutOps
import QuantumSpectral.CompactTrials

namespace QuantumSpectral
open Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T : Set (Space m)} {r a : ℝ}

/-- A finite menu of tests covers the null family at a strict success threshold.
Each test still satisfies the bound on the entire alternative family. -/
theorem finite_strong_cover (hs : StateFamily S) (hc : IsCompact S)
    (h : ∀ Z ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ p : ℝ, Real.exp (-(n:ℝ)*a) < p ∧
      StrongFeasible {Z} T n r p) :
    ∃ k : ℕ, 0 < k ∧ ∃ n : Fin k → ℕ, ∃ f : Fin k → Space m → ℝ,
      (∀ i, 0 < n i ∧ Readout m (n i) (f i) ∧
        ∀ Z ∈ T, f i Z ≤ Real.exp (-(n i : ℝ)*r)) ∧
      ∀ Z ∈ S, ∃ i, Real.exp (-(n i : ℝ)*a) < f i Z := by
  classical
  let I := {b : ℕ × (Space m → ℝ) // 0 < b.1 ∧ Readout m b.1 b.2 ∧
    ∀ Z ∈ T, b.2 Z ≤ Real.exp (-(b.1 : ℝ)*r)}
  let U (i : I) := {Z : ↥S | Real.exp (-(i.val.1 : ℝ)*a) < i.val.2 Z.val}
  have op (i : I) : IsOpen (U i) := by
    exact isOpen_lt continuous_const
      (i.property.2.1.trial.continuous (continuous_subtype_val : Continuous (Subtype.val : ↥S → Space m))
        (fun Z => (hs.2 Z.val Z.property).1))
  have cov : (univ : Set ↥S) ⊆ ⋃ i, U i := by
    intro Z _
    obtain ⟨n,hn,p,hp,f,hf,lo,hi⟩ := h Z.val Z.property
    exact mem_iUnion.mpr ⟨⟨(n,f), hn, hf, hi⟩, hp.trans_le (lo _ (mem_singleton _))⟩
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  let k := Fintype.card ↥s
  let e : Fin k ≃ ↥s := (Fintype.equivFin ↥s).symm
  have hit (Z : ↥S) : ∃ i, Z ∈ U (e i).val := by
    obtain ⟨j,hj,hZ⟩ := mem_iUnion₂.mp (sub (mem_univ Z))
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    exact ⟨i,by rw [hi]; exact hZ⟩
  obtain ⟨Z,hZ⟩ := hs.1
  obtain ⟨i,_⟩ := hit ⟨Z,hZ⟩
  exact ⟨k, Nat.zero_lt_of_lt i.isLt, fun j => (e j).val.val.1,
    fun j => (e j).val.val.2, fun j => (e j).val.property, fun Y hY => hit ⟨Y,hY⟩⟩

end QuantumSpectral
