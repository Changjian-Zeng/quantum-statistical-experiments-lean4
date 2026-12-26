import QuantumSynergy.ZeroSearchProduct

/-! A bounded search for words with vanishing matrix product. -/
namespace QuantumSynergy
open MultiHypCatalysis

namespace ZeroWords

private abbrev Letter := Fin 6
private abbrev Words := List (List Letter)

private def expand (ws : Words) : Words :=
  [] :: (List.finRange 6).flatMap (fun a => ws.map (a :: ·))

private theorem expand_prim : Primrec expand := by
  let extend := fun (x : Words × Letter) (w : List Letter) => x.2 :: w
  have pe : Primrec₂ extend :=
    Primrec₂.mk (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  let prefixWords := fun (ws : Words) (a : Letter) => ws.map (a :: ·)
  have pp : Primrec₂ prefixWords := Primrec₂.mk (Primrec.list_map Primrec.fst pe)
  exact Primrec.list_cons.comp (Primrec.const [])
    (Primrec.list_flatMap (Primrec.const (List.finRange 6)) pp)

private def bounded (k : ℕ) : Words := expand^[k] [[]]

private theorem bounded_prim : Primrec bounded := by
  have step : Primrec₂ (fun (_ : ℕ) (ws : Words) => expand ws) :=
    Primrec₂.mk (expand_prim.comp Primrec.snd)
  exact Primrec.nat_iterate Primrec.id (Primrec.const [[]]) step

private theorem mem_bounded (k : ℕ) (w : List Letter) : w ∈ bounded k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [bounded]
  | succ k ih =>
    have eq : bounded (k+1) = expand (bounded k) := Function.iterate_succ_apply' _ _ _
    rw [eq]
    cases w with
    | nil => simp [expand]
    | cons a w => simp [expand, List.mem_flatMap, List.mem_map, ih]

def search {d : ℕ} (T : CodeTable d) (k : ℕ) := (bounded k).any (detects T)

theorem search_prim {d : ℕ} : Primrec₂ (@search d) := by
  let test := fun (x : CodeTable d × ℕ) (w : List Letter) => detects x.1 w
  have pt : Primrec₂ test := Primrec₂.mk
    (detects_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk (Primrec.list_any (bounded_prim.comp Primrec.snd) pt)

theorem search_iff {d : ℕ} (T : CodeTable d) (k : ℕ) :
    search T k = true ↔ ∃ w : List (Fin 6), w.length ≤ k ∧
      matWordProd (interpret (readCode T)) w = 0 := by
  simp only [search, List.any_eq_true, mem_bounded, detects_iff]

end ZeroWords

theorem zero_search (d : ℕ) :
    ∃ f : CodeTable d → ℕ → Bool, Primrec₂ f ∧
      ∀ T k, f T k = true ↔ ∃ w : List (Fin 6), w.length ≤ k ∧
        matWordProd (interpret (readCode T)) w = 0 :=
  ⟨ZeroWords.search, ZeroWords.search_prim, ZeroWords.search_iff⟩

end QuantumSynergy
