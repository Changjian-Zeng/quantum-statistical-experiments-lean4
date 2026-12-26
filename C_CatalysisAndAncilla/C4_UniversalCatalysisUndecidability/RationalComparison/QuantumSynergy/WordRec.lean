import QuantumSynergy.WordRecTable

/-! Primitive recursive coding of the rational six-dimensional rotation
associated with a pair of signed words. Read each word from the right,
so inserting its first letter multiplies the rotation on the left. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix RotationCodes

private theorem prim_letters (f : Bool × Bool → Table) : Primrec f := by
  have h : Primrec (fun a : Bool × Bool =>
      cond a.1 (cond a.2 (f (true,true)) (f (true,false)))
        (cond a.2 (f (false,true)) (f (false,false)))) :=
    Primrec.cond Primrec.fst
      (Primrec.cond Primrec.snd (Primrec.const _) (Primrec.const _))
      (Primrec.cond Primrec.snd (Primrec.const _) (Primrec.const _))
  refine h.of_eq ?_
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

private theorem read_rotation (φ : FreeGroup Bool →* SOGroup 6 ℚ) :
    ∃ f : List (Bool × Bool) → Table, Primrec f ∧
      ∀ w, decode (f w) = (φ (FreeGroup.mk w)).mat := by
  obtain ⟨mul,pm,hm⟩ := multiplication
  obtain ⟨unit,hu⟩ := represent (1 : Matrix (Fin 6) (Fin 6) ℚ)
  choose letter hl using fun a : Bool × Bool => represent (φ (FreeGroup.mk [a])).mat
  let step := fun (_ : List (Bool × Bool)) (p : (Bool × Bool) × Table) =>
    mul (letter p.1) p.2
  have ps : Primrec₂ step :=
    Primrec₂.mk (pm.comp ((prim_letters letter).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  refine ⟨fun w => w.foldr (fun a t => mul (letter a) t) unit,
    Primrec.list_foldr Primrec.id (Primrec.const unit) ps, ?_⟩
  intro w
  change decode (w.foldr (fun a t => mul (letter a) t) unit) = _
  induction w with
  | nil =>
    change decode unit = (φ 1).mat
    rw [hu, map_one, SOGroup.mat_one]
  | cons a w ih =>
    have split : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    rw [List.foldr_cons, hm, hl, ih, split, map_mul, SOGroup.mat_mul]

theorem word_prim :
    ∃ F : (List (Bool × Bool) × List (Bool × Bool)) → Fin 6 → Fin 6 → Triple,
      Primrec F ∧ ∀ x i j, value (F x i j) =
        (f2ProdToSO6 (FreeGroup.mk x.1, FreeGroup.mk x.2)).mat i j := by
  let left : FreeGroup Bool →* SOGroup 6 ℚ :=
    { toFun := fun g => f2ProdToSO6 (g, 1)
      map_one' := map_one f2ProdToSO6
      map_mul' := by intro a b; rw [← map_mul]; simp }
  let right : FreeGroup Bool →* SOGroup 6 ℚ :=
    { toFun := fun g => f2ProdToSO6 (1, g)
      map_one' := map_one f2ProdToSO6
      map_mul' := by intro a b; rw [← map_mul]; simp }
  obtain ⟨f,pf,hf⟩ := read_rotation left
  obtain ⟨g,pg,hg⟩ := read_rotation right
  obtain ⟨mul,pm,hm⟩ := multiplication
  refine ⟨fun x => mul (f x.1) (g x.2), pm.comp (pf.comp Primrec.fst) (pg.comp Primrec.snd), ?_⟩
  rintro ⟨u,v⟩ i j
  have eq : decode (mul (f u) (g v)) = (f2ProdToSO6 (FreeGroup.mk u, FreeGroup.mk v)).mat := by
    rw [hm, hf, hg, ← SOGroup.mat_mul]
    change (f2ProdToSO6 (FreeGroup.mk u, 1) * f2ProdToSO6 (1, FreeGroup.mk v)).mat = _
    rw [← map_mul]
    simp
  exact congrFun (congrFun eq i) j

end QuantumSynergy
