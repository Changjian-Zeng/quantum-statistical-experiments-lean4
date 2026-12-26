import QuantumSynergy.WordRec
import QuantumSynergy.SixRec
import QuantumSynergy.OutputRec
import QuantumSynergy.RatReduction

namespace QuantumSynergy
open MultiHypCatalysis Matrix
variable {s d : ℕ}

noncomputable def experimentOfCode (T : CodeTable d) := interpret (readCode T)

theorem encoded_gram (g : Fin s → WordPair) :
    ∃ G : Input → CodeMat (Size s) (Size s), Computable G ∧
      ∀ x, unpack (G x) = wordGram g x := by
  obtain ⟨T,ht,et⟩ := word_prim
  obtain ⟨G,hg,eg⟩ := gram_rec (fun i => (f2ProdToSO6 (g i)).mat) T ht.to_comp
  refine ⟨G,hg,fun x => ?_⟩
  have eq : Matrix.of (fun i j => value (T x i j)) = wordCode x.1 x.2 := by
    rw [word_eval]
    exact Matrix.ext (et x)
  ext i j
  exact (eg x i j).trans (by rw [eq]; rfl)

theorem gram_solutions (hs : 1 ≤ s) (g : Fin s → WordPair) :
    ∃ V : Input → CodeMat (Ambient s) (Size s), Computable V ∧
      ∀ x, (unpack (V x)).transpose * unpack (V x) = wordGram g x := by
  obtain ⟨G,hg,spec⟩ := encoded_gram g
  have ok (x : Input) : ∃ W : CodeMat (Ambient s) (Size s),
      ∀ i j, (∑ k, value (W k i) * value (W k j)) = value (G x i j) := by
    let U := frameCode (wordGram g x)
    have e : U.transpose * U = unpack (G x) :=
      (frameCode_correct _ (wordGram_pd hs g x)).trans (spec x).symm
    choose W hw using (show ∀ i j, ∃ t, value t = U i j from fun i j => value_surjective _)
    refine ⟨W, fun i j => ?_⟩
    simp only [hw]
    exact congrArg (fun A => A i j) e
  obtain ⟨V,hv,h⟩ := gram_search G hg ok
  exact ⟨V,hv,fun x => (Matrix.ext (h x)).trans (spec x)⟩

/-- A total reduction on finite lists for every fixed generator table.
The search picks a rational representative. Its entries need not coincide
with the output of the explicit elimination algorithm. -/
theorem effective_tables (hs : 1 ≤ s) (g : Fin s → WordPair) :
    ∃ F : Input → CodeTable (Ambient s), Computable F ∧
      ∀ x, Represents (experimentOfCode (F x)) (catalystOfF2ProdWord hs g (asWord x)) := by
  obtain ⟨V,hv,eq⟩ := gram_solutions hs g
  obtain ⟨F,hf,ef⟩ := output_rec s V hv
  refine ⟨F,hf,fun x => ?_⟩
  unfold experimentOfCode
  rw [ef]
  exact assembly hs g _ _ (eq x)

end QuantumSynergy
