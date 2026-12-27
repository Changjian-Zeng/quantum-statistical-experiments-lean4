import InvariantGram

noncomputable section
namespace StateMixtures
open Matrix
open scoped ComplexOrder
variable {I L G : Type} [Group G]

def indicatorBasis [DecidableEq L] (key : I → I → L) (l : L) : Matrix I I ℂ :=
  Matrix.of fun i j => if key i j = l then 1 else 0

theorem indicator_span [Fintype L] [DecidableEq L] (p : G →* Equiv.Perm I)
    (key : I → I → L)
    (hk : ∀ i j u v, key i j = key u v → ∃ g : G, p g i = u ∧ p g j = v)
    (A : Matrix I I ℂ) (ha : Invariant p A) :
    ∃ z : L → ℂ, A = ∑ l, z l • indicatorBasis key l := by
  classical
  have ex (l : L) : ∃ z : ℂ, ∀ i j, key i j = l → A i j = z := by
    by_cases h : ∃ u v, key u v = l
    · obtain ⟨u,v,hu⟩ := h
      refine ⟨A u v,fun i j hij => ?_⟩
      obtain ⟨g,gi,gj⟩ := hk i j u v (hij.trans hu.symm)
      have t : A (p g i) (p g j) = A i j := congrArg (fun B => B i j) (ha g)
      rw [gi,gj] at t
      exact t.symm
    · exact ⟨0,fun i j h' => False.elim (h ⟨i,j,h'⟩)⟩
  choose z hz using ex
  refine ⟨z,?_⟩
  ext i j
  rw [Matrix.sum_apply]
  simp [indicatorBasis,Matrix.smul_apply,hz (key i j) i j rfl]

variable {J : Type} [Fintype I] [DecidableEq J]

def pairCounts (x y : I → J) (a : J × J) : Fin (Fintype.card I + 1) :=
  ⟨Fintype.card {i | (x i,y i) = a},Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

theorem pairCounts_perm (x y u v : I → J)
    (h : pairCounts x y = pairCounts u v) :
    ∃ e : Equiv.Perm I, x ∘ e.symm = u ∧ y ∘ e.symm = v := by
  let f := fun i => (x i,y i)
  let g := fun i => (u i,v i)
  have hc (a : J × J) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} :=
    congrArg Fin.val (congrFun h a)
  let E := fun a => Fintype.equivOfCardEq (hc a)
  let e := Equiv.ofFiberEquiv (f := f) (g := g) E
  have t (i : I) : g i = f (e.symm i) := by
    have r : g (e (e.symm i)) = f (e.symm i) := Equiv.ofFiberEquiv_map E _
    rwa [e.apply_symm_apply] at r
  exact ⟨e,funext fun i => congrArg Prod.fst (t i).symm,
    funext fun i => congrArg Prod.snd (t i).symm⟩

def wordsAction (I J : Type) : Equiv.Perm I →* Equiv.Perm (I → J) where
  toFun e := {
    toFun := fun x => x ∘ e.symm
    invFun := fun x => x ∘ e
    left_inv := fun x => by funext i; simp
    right_inv := fun x => by funext i; simp }
  map_one' := rfl
  map_mul' _ _ := rfl

def blockAction (I J U V : Type) :
    Equiv.Perm I × Equiv.Perm U →* Equiv.Perm ((I → J) × (U → V)) where
  toFun g := Equiv.prodCongr (wordsAction I J g.1) (wordsAction U V g.2)
  map_one' := rfl
  map_mul' _ _ := rfl

variable {U V : Type} [Fintype U] [DecidableEq V]
def blockCounts (x y : (I → J) × (U → V)) :=
  (pairCounts x.1 y.1,pairCounts x.2 y.2)

variable [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq U]

theorem block_gram_iff {M : Matrix ((I → J) × (U → V)) ((I → J) × (U → V)) ℂ}
    (hm : Invariant (blockAction I J U V) M) (hh : M.IsHermitian) :
    M.PosSemidef ↔ (orbitGram (indicatorBasis blockCounts) M).PosSemidef := by
  apply orbit_gram_iff _ hm hh
  apply indicator_span
  intro x y u v h
  obtain ⟨e,ex,ey⟩ := pairCounts_perm x.1 y.1 u.1 v.1 (congrArg Prod.fst h)
  obtain ⟨f,fx,fy⟩ := pairCounts_perm x.2 y.2 u.2 v.2 (congrArg Prod.snd h)
  exact ⟨(e,f),Prod.ext ex fx,Prod.ext ey fy⟩

end StateMixtures
