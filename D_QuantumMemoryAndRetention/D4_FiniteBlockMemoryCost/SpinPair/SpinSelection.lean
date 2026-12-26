import SpinAbsorption

noncomputable section
namespace SpinGrouped
open Matrix BlockDiagMemory QuantumCommon GroupScales Real
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1300000

variable {p q c s κ ε β C d L a : ℝ} {n m : ℕ}

theorem interior_matches {M t : ℕ} {u : Fin M → spinSpace n} {e : ℤ → spinSpace m}
    (hp : 0 < p) (hp' : p < 1/2) (ha : 0 < a) (hm : m ≤ n)
    (hC : spinUpper a / spinLower a ≤ C) (hi : Set.InjOn e (spanSet M t))
    (h : ∀ (i : Fin M) (x : ℤ), |x - (i.val:ℤ)| < (t:ℤ) →
      Interior a (u i) ∧ Interior a (e x) ∧ β*d ≤ rate p (u i) - rate p (e x)) :
    Matches p (share β C d M) t (weight p ∘ u) e := by
  apply scaled_matches ((div_pos (spin_upper_pos ha) (spin_lower_pos ha)).le.trans hC) hi
  intro i x hx
  obtain ⟨hu,he,gap⟩ := h i x hx
  refine (weight_ratio hp hp' ha hm hu he gap).trans ?_
  rw [factor,neg_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (exp_pos _).le) (weight_pos hp hp' _).le

/-- Residual entries use the proportional target positions even when
the corresponding triangular average is not needed. -/
def remainder {I J : Type} (c s : ℝ) (u : I ↪ spinSpace n) (v : J ↪ spinSpace n)
    (f : I → spinSpace m) (g : J → spinSpace m) (P : I → J → ℂ) (i : I) (j : J) :=
  (spinTurn c s n (u i) (v j) - P i j) / spinTurn c s m (f i) (g j)

def Selection (p q c s κ ε β C L : ℝ) (n m : ℕ) : Prop :=
  let d := ((n-m:ℕ):ℝ)
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
    (M H : B → ℕ) (I J : B → Type) (_ : ∀ b, Fintype (I b)) (_ : ∀ b, Fintype (J b))
    (u : (Σ b, Columns M I b) ↪ spinSpace n) (v : (Σ b, Columns H J b) ↪ spinSpace n)
    (f : (Σ b, Columns M I b) → spinSpace m) (g : (Σ b, Columns H J b) → spinSpace m),
    let P := fun x (i : Fin (M x)) (j : Fin (H x)) =>
      spinTurn c s n (u ⟨x,.inl i⟩) (v ⟨x,.inl j⟩)
    let Q := component I J P
    let R := remainder c s u v f g Q
    (∀ x, Panel p q c s κ ε n d (share β C d (M x)) (share β C d (H x)) m
      (fun i => weight p (u ⟨x,.inl i⟩)) (fun j => weight q (v ⟨x,.inl j⟩)) (P x)) ∧
    (∀ i j, spinTurn c s n (u i) (v j) ≠ Q i j → spinTurn c s m (f i) (g j) ≠ 0) ∧
    (∀ x, rate p x ≤ (n:ℝ)*L+4*log ((n:ℝ)+1) → x ∈ Set.range u) ∧
    (∀ x, rate q x ≤ (n:ℝ)*L+4*log ((n:ℝ)+1) → x ∈ Set.range v) ∧
    SmallCells p β C d u f R ∧ SmallCells q β C d v g (fun j i => R i j)

theorem Selection.conditions (sel : Selection p q c s κ ε β C L n m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hn : 1 ≤ (n:ℝ)) (hm : 0 < m) (hmn : m ≤ n) (hc : 0 < κ) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ))
    (hl : exp (-(n:ℝ)*L) ≤ 1/2) :
    Conditions p q c s κ ε β C 6 (exp (-(n:ℝ)*L)) n m := by
  obtain ⟨B,ib,db,M,H,I,J,fi,fj,u,v,f,g,pan,nz,hu,hv,lp,lq⟩ := sel
  let d := ((n-m:ℕ):ℝ)
  let P := fun x (i : Fin (M x)) (j : Fin (H x)) =>
      spinTurn c s n (u ⟨x,.inl i⟩) (v ⟨x,.inl j⟩)
  let Q := component I J P
  let R := remainder c s u v f g Q
  refine ⟨B,ib,db,M,H,I,J,fi,fj,u,v,f,g,fun x => share β C d (M x),
    fun x => share β C d (H x),P,R,pan,?_,cell_sum v hn hc hb hC hd lp,
    cell_sum u hn hc hb hC hd lq,cell_weight v hp hp' hn hm hmn hc hb hC hd lp
      (share_bound u hn hc hb hC hd) hu hl,
    cell_weight u hq hq' hn hm hmn hc hb hC hd lq (share_bound v hn hc hb hC hd) hv hl⟩
  intro i j
  change spinTurn c s n (u i) (v j) = Q i j +
    ((spinTurn c s n (u i) (v j) - Q i j) / spinTurn c s m (f i) (g j)) * spinTurn c s m (f i) (g j)
  by_cases e : spinTurn c s n (u i) (v j) = Q i j
  · rw [e,sub_self,zero_div,zero_mul,add_zero]
  · rw [div_mul_cancel₀ _ (nz i j e),add_sub_cancel]

theorem selected_bound {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q c s : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < c ∧ 0 < s ∧ c^2+s^2=1 ∧
      (∀ l, spinPairExact X Y p q c s l) ∧
      ∀ (L κ ε β C : ℝ) (n m : ℕ), 0 < m → m ≤ n → 0 < κ → 0 < ε → 0 < β → 0 ≤ C →
      scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) → exp (-(n:ℝ)*L) ≤ 1/2 →
      Selection p q c s κ ε β C L n m →
      ∃ K : ℕ, (K:ℝ) ≤ (8+64/(κ^2*ε))*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
        spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*L)) := by
  obtain ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,basis,h⟩ := grouped_bound hx hy hX hY hne
  refine ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,basis,?_⟩
  intro L κ ε β C n m hm hmn hκ he hb hC hd hl sel
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact h L κ ε β C 6 n m hn hκ he hb hC hd
    (sel.conditions hp hp' hq hq' hn hm hmn hκ hb hC hd hl)

end SpinGrouped
