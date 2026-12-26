import QuantumSynergy.CodeData

/-! Exact primitive recursive tests for vanishing of an ordered product.
The empty product is the identity, including for dimension zero. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

namespace ZeroWords

variable {d : ℕ}

private theorem finite_map {α β : Type} [Primcodable α] [Primcodable β]
    {n : ℕ} {f : α → Fin n → β} (hf : ∀ i, Primrec (fun a => f a i)) : Primrec f := by
  exact (Primrec.vector_get'.comp (Primrec.vector_ofFn hf)).of_eq fun a => by
    funext i
    simp

private def multiply (A B : CodeMat d d) : CodeMat d d :=
  fun i j => tSum fun k => ttimes (A i k) (B k j)

private theorem multiply_spec (A B : CodeMat d d) :
    unpack (multiply A B) = unpack A * unpack B := by
  ext i j
  simp only [multiply, unpack, Matrix.of_apply, Matrix.mul_apply, value_sum, value_times]

private theorem cell (i j : Fin d) : Primrec (fun t : CodeMat d d => t i j) :=
  Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)) (Primrec.const j)

private theorem multiply_prim : Primrec₂ (@multiply d) := by
  apply Primrec₂.mk
  unfold multiply
  apply finite_map
  intro i
  apply finite_map
  intro j
  apply prim_sum.comp
  apply finite_map
  intro k
  exact prim_times.comp ((cell i k).comp Primrec.fst) ((cell k j).comp Primrec.snd)

private def identityCode (d : ℕ) : CodeMat d d :=
  fun i j => if i = j then (1,0,0) else (0,0,0)

private theorem identity_spec : extendQ (unpack (identityCode d)) = 1 := by
  ext i j
  by_cases e : i = j <;> simp [extendQ, unpack, identityCode, Matrix.one_apply, value, e]

private def wordCodeProd (T : CodeTable d) (w : List (Fin 6)) : CodeMat d d :=
  w.foldr (fun a acc => multiply (T a) acc) (identityCode d)

private theorem product_prim : Primrec₂ (@wordCodeProd d) := by
  let step := fun (x : CodeTable d × List (Fin 6)) (p : Fin 6 × CodeMat d d) =>
    multiply (x.1 p.1) p.2
  have ps : Primrec₂ step :=
    Primrec₂.mk (multiply_prim.comp
      (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.snd (Primrec.const (identityCode d)) ps)

private theorem product_spec (T : CodeTable d) (w : List (Fin 6)) :
    extendQ (unpack (wordCodeProd T w)) = matWordProd (interpret (readCode T)) w := by
  induction w with
  | nil => exact identity_spec
  | cons a w ih =>
    change extendQ (unpack (multiply (T a) (wordCodeProd T w))) = _
    rw [multiply_spec, extend_mul, ih, matWordProd_cons]
    rfl

private def every : {r : ℕ} → (Fin r → Bool) → Bool
  | 0, _ => true
  | _ + 1, f => f 0 && every (fun i => f i.succ)

private theorem every_iff (v : Fin d → Bool) : every v = true ↔ ∀ i, v i = true := by
  induction d with
  | zero => simp [every]
  | succ n ih => rw [every, Bool.and_eq_true, ih, Fin.forall_fin_succ]

private theorem prim_every {α : Type} [Primcodable α] {f : α → Fin d → Bool}
    (hf : ∀ i, Primrec (fun x => f x i)) : Primrec fun x => every (f x) := by
  induction d with
  | zero => exact Primrec.const true
  | succ n ih =>
    exact Primrec.and.comp (hf 0) (ih (f := fun x i => f x i.succ) fun i => hf i.succ)

def detects (T : CodeTable d) (w : List (Fin 6)) : Bool :=
  every fun i => every fun j => teq (wordCodeProd T w i j) (0,0,0)

theorem detects_prim : Primrec₂ (@detects d) := by
  apply Primrec₂.mk
  unfold detects
  apply prim_every
  intro i
  apply prim_every
  intro j
  exact prim_teq.comp ((cell i j).comp (product_prim.comp Primrec.fst Primrec.snd)) (Primrec.const _)

theorem detects_iff (T : CodeTable d) (w : List (Fin 6)) :
    detects T w = true ↔ matWordProd (interpret (readCode T)) w = 0 := by
  rw [← product_spec, ← Matrix.ext_iff]
  simp [detects, every_iff, teq_iff, extendQ, unpack, show value (0,0,0) = 0 by simp [value]]

end ZeroWords
end QuantumSynergy
