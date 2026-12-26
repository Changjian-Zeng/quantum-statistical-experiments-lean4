import DirectBoundary
import QuantumSpectral.RegTight

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {X Y : Fin 2 → Space m}

theorem testing_pair_family (hx : ∀ i, (X i).PosDef) (tx : ∀ i, (X i).trace = 1) :
    StateFamily {X 0,X 1} := by
  refine ⟨⟨X 0,by simp⟩,?_⟩
  intro Z hZ
  simp only [mem_insert_iff,mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl
  · exact ⟨(hx 0).posSemidef,tx 0⟩
  · exact ⟨(hx 1).posSemidef,tx 1⟩

/-- Both direct exponents and the strong converse bound for the same four states.
The direct equality test uses only single-copy paths and strict cuts below the bound. -/
theorem faithful_testing_bounds [Nonempty (Fin m)]
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (tx : ∀ i, (X i).trace = 1) (ty : ∀ i, (Y i).trace = 1) (r : ℝ) :
    let D := direct (repeated X) (repeated Y)
    let S := ({X 0,X 1} : Set (Space m))
    let T := ({Y 0,Y 1} : Set (Space m))
    let H := x168 X Y r
    let G := x169 (X 0) (X 1) (Y 0) (Y 1) r
    D false r = D true r ∧
    (∀ o, D o r ≤ H) ∧
    (∀ o, D o r = H ↔ ∀ d : ℝ, (d:EReal) < H → pathRadius (range X) (range Y) d r < 1) ∧
    (∀ o, D o r = H ↔ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      pairRate (matTensorPow (testingArc X s)) (matTensorPow (testingArc Y t)) o r = D o r) ∧
    sInf (strictSubCosts S T r) = sInf (strictCosts S T r) ∧
    G ≤ ↑(sInf (strictCosts S T r)) ∧
    (G = ↑(sInf (strictCosts S T r)) ↔
      ∃ Z ∈ S, ∃ t ∈ Icc (0:ℝ) 1,
        strongRate {Z} {testingArc Y t} r = strongRate S T r) := by
  obtain ⟨e,l,k⟩ := x169_tight (testing_pair_family hx tx) (testing_pair_family hy ty) r
  refine ⟨cuts_equal (fun d => (testing_path_cut hx hy false d r).trans (testing_path_cut hx hy true d r).symm),
    fun o => x168_upper hx hy o r,fun o => x168_radius hx hy o r,fun o => x168_pair hx hy o r,
    e,l,k.trans ?_⟩
  refine exists_congr fun Z => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun ht => ?_
  rw [testingArc_weighted hy ht]

end QuantumSpectral

#print axioms QuantumSpectral.testing_pair_family
#print axioms QuantumSpectral.faithful_testing_bounds
