import SpinRectangles

noncomputable section
namespace SpinGrouped
open Module Matrix BlockDiagMemory QuantumCommon GroupScales
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1300000

/-- The data are scalar. The two injections enumerate retained source positions,
and the two target functions are allowed to have arbitrary repeated values. -/
def Conditions (p q c s κ ε β C k δ : ℝ) (n m : ℕ) : Prop :=
  let d := ((n-m:ℕ):ℝ)
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
    (L H : B → ℕ) (I J : B → Type) (_ : ∀ b, Fintype (I b)) (_ : ∀ b, Fintype (J b))
    (u : (Σ b, Columns L I b) ↪ spinSpace n) (v : (Σ b, Columns H J b) ↪ spinSpace n)
    (a : (Σ b, Columns L I b) → spinSpace m) (b : (Σ b, Columns H J b) → spinSpace m)
    (z t : B → ℝ) (P : ∀ x, Fin (L x) → Fin (H x) → ℂ)
    (R : (Σ x, Columns L I x) → (Σ x, Columns H J x) → ℂ),
    (∀ x, Panel p q c s κ ε n d (z x) (t x) m
      (fun i => weight p (u ⟨x,.inl i⟩)) (fun j => weight q (v ⟨x,.inl j⟩)) (P x)) ∧
    (∀ i j, spinTurn c s n (u i) (v j) =
      component I J P i j + R i j * spinTurn c s m (a i) (b j)) ∧
    (∀ i, ∑ j, ‖R i j‖ ≤ slack n d β C k) ∧ (∀ j, ∑ i, ‖R i j‖ ≤ slack n d β C k) ∧
    Admissible p δ (∑ x, z x) u a (fun i => ∑ j, ‖R i j‖) ∧
    Admissible q δ (∑ x, t x) v b (fun j => ∑ i, ‖R i j‖)

variable {p q c s κ ε β C k δ : ℝ} {n m : ℕ}
  {X Y : Matrix (Fin 2) (Fin 2) ℂ}

theorem Conditions.physical (h : Conditions p q c s κ ε β C k δ n m)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) (basis : ∀ l, spinPairExact X Y p q c s l)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hδ : 0 ≤ δ)
    (hn : 1 ≤ (n:ℝ)) (hc : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C k 0 * Real.log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ)) :
    ∃ K : ℕ, (K:ℝ) ≤ (8+64/(κ^2*ε))*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
      spinOriginal X Y hx hy n m K (fun _ => δ) := by
  obtain ⟨B,ib,db,L,H,I,J,fi,fj,u,v,a,b,z,t,P,R,g,cr,rows,cols,left,right⟩ := h
  have near := rectangles (w := weight p ∘ u) (h := weight q ∘ v)
    hp hp' hq hq' hu hn hc he hb hC hd (fun i => (weight_pos hp hp' (u i)).le)
    (fun j => (weight_pos hq hq' (v j)).le) g
  exact physical_bound hx hy basis hp hp' hq hq' hu hδ hc he hn
    (zero_lt_one.trans_le (scale_initial hn he hd).1) near cr
    (fun i => by rw [sub_sub_cancel]; exact rows i)
    (fun j => by rw [sub_sub_cancel]; exact cols j) left right

theorem grouped_bound (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q c s : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < c ∧ 0 < s ∧ c^2+s^2=1 ∧
      (∀ l, spinPairExact X Y p q c s l) ∧
      ∀ (L κ ε β C k : ℝ) (n m : ℕ), 1 ≤ (n:ℝ) → 0 < κ → 0 < ε → 0 < β → 0 ≤ C →
      scaleStart κ ε β C k 0 * Real.log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) →
      Conditions p q c s κ ε β C k (Real.exp (-(n:ℝ)*L)) n m →
      ∃ K : ℕ, (K:ℝ) ≤ (8+64/(κ^2*ε))*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
        spinOriginal X Y hx hy n m K (fun _ => Real.exp (-(n:ℝ)*L)) := by
  obtain ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,basis⟩ := spin_pair_strict X Y hx hy hX hY hne
  refine ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,basis,?_⟩
  intro L κ ε β C k n m hn hκ he hb hC hd h
  exact h.physical hx hy basis hp hp' hq hq' hu (Real.exp_pos _).le hn hκ he hb hC hd

end SpinGrouped
