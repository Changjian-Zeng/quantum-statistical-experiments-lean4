module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-!
# Three-Variable Schur Polynomials via SSYT, Bialternant Formula, Weyl Dimension, and `GL₃` `(Sym² ℂ³)^{⊗ 3}` Strict Multiplicity Positivity

This module provides a complete combinatorial and algebraic formalization of three-variable Schur
polynomials and proves the strict multiplicity positivity of all three-row partitions in the
`216`-dimensional `GL₃` source `(Sym² ℂ³)^{⊗ 3}`:

1. **Genuine Semistandard Young Tableaux (`SSYT3`) and Three-Variable Schur Polynomials**:
   - Three-row partitions `Partition3` (`λ₁ ≥ λ₂ ≥ λ₃ ≥ 0`), Young diagram cells `YoungCell3 λ`,
     and genuine row-weakly-increasing, column-strictly-increasing fillings `SSYT3 λ`;
   - Exact combinatorial Schur polynomial `schurPoly3 λ = ∑_{T ∈ SSYT3 λ} x₀^{w₀(T)} x₁^{w₁(T)} x₂^{w₂(T)}`
     in `MvPolynomial (Fin 3) ℚ`, quadratic complete homogeneous symmetric polynomial
     `h2Poly3 = x₀² + x₁² + x₂² + x₀ x₁ + x₀ x₂ + x₁ x₂`, Vandermonde determinant
     `vandermonde3 = (x₀ - x₁)(x₀ - x₂)(x₁ - x₂)`, and `S₃`-alternants
     `altPoly3 m₀ m₁ m₂ = ∑_{σ ∈ S₃} sgn(σ) x_{σ(0)}^{m₀} x_{σ(1)}^{m₁} x_{σ(2)}^{m₂}`.
2. **Gelfand–Tsetlin Bijection, Universal Bialternant Identity, and Universal Weyl Dimension Formula**:
   - Explicit bijection `ssyt3EquivGT3 λ : SSYT3 λ ≃ GT3Pattern λ`;
   - Universal Cauchy/Jacobi–Trudi bialternant identity for **every** three-row partition `λ`:
     `vandermonde3 * schurPoly3 λ = altPoly3 (λ₁ + 2) (λ₂ + 1) λ₃`;
   - Universal `GL₃` Weyl dimension formula for **every** three-row partition `λ`:
     `eval (1, 1, 1) (schurPoly3 λ) = (Fintype.card (SSYT3 λ) : ℚ) = (λ₁ - λ₂ + 1)(λ₁ - λ₃ + 2)(λ₂ - λ₃ + 1) / 2`.
3. **Complete 7-Sector Character Decomposition, Uniqueness, Strict Positivity, and `216 = 6³` Conservation**:
   - Exhaustive classification of all three-row partitions of `6`:
     `[(6,0,0), (5,1,0), (4,2,0), (4,1,1), (3,3,0), (3,2,1), (2,2,2)]`;
   - Exact character decomposition `h2Poly3 ^ 3 = 1 s_{(6,0,0)} + 2 s_{(5,1,0)} + 3 s_{(4,2,0)} + 1 s_{(4,1,1)} + 1 s_{(3,3,0)} + 2 s_{(3,2,1)} + 1 s_{(2,2,2)}`;
   - Linear independence of all three-row Schur polynomials via leading strictly decreasing
     alternant monomials `x₀^{λ₁+2} x₁^{λ₂+1} x₂^{λ₃}`, uniqueness of the multiplicities
     `(1, 2, 3, 1, 1, 2, 1)`, and universal strict positivity `∀ λ (|λ| = 6), N₃(λ) ≥ 1`;
   - Irreducible dimensions `(28, 35, 27, 10, 10, 8, 1)` and exact dimension conservation
     `1·28 + 2·35 + 3·27 + 1·10 + 1·10 + 2·8 + 1·1 = 216 = h₂(1,1,1)³ = 6³`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SchurWeylBlock.ConcreteSchurMultiplicity

open BigOperators MvPolynomial

/-! ## 1. Three-Row Partitions, Semistandard Young Tableaux, and Schur Polynomials -/

/-- A three-row integer partition `λ = (l1, l2, l3)` with `l1 ≥ l2 ≥ l3 ≥ 0`. -/
structure Partition3 where
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  h12 : l2 ≤ l1
  h23 : l3 ≤ l2
  deriving DecidableEq

namespace Partition3

/-- Total weight `|λ| = λ₁ + λ₂ + λ₃`. -/
def size (lam : Partition3) : ℕ := lam.l1 + lam.l2 + lam.l3

@[ext]
lemma ext {a b : Partition3} (h1 : a.l1 = b.l1) (h2 : a.l2 = b.l2) (h3 : a.l3 = b.l3) :
    a = b := by
  cases a; cases b; subst h1; subst h2; subst h3; rfl

end Partition3

/-- Cells of the three-row Young diagram of shape `λ`:
`Sum.inl (Sum.inl c)` is row 0 (`c : Fin λ₁`),
`Sum.inl (Sum.inr c)` is row 1 (`c : Fin λ₂`), and
`Sum.inr c` is row 2 (`c : Fin λ₃`). -/
abbrev YoungCell3 (lam : Partition3) : Type :=
  (Fin lam.l1 ⊕ Fin lam.l2) ⊕ Fin lam.l3

/-- Defining axioms of a semistandard Young tableau of shape `λ` in alphabet `Fin 3 = {0, 1, 2}`:
weakly increasing along each row and strictly increasing down each column. -/
def IsSSYT3 (lam : Partition3) (T : YoungCell3 lam → Fin 3) : Prop :=
  (∀ c₁ c₂ : Fin lam.l1, c₁ ≤ c₂ → T (Sum.inl (Sum.inl c₁)) ≤ T (Sum.inl (Sum.inl c₂))) ∧
  (∀ c₁ c₂ : Fin lam.l2, c₁ ≤ c₂ → T (Sum.inl (Sum.inr c₁)) ≤ T (Sum.inl (Sum.inr c₂))) ∧
  (∀ c₁ c₂ : Fin lam.l3, c₁ ≤ c₂ → T (Sum.inr c₁) ≤ T (Sum.inr c₂)) ∧
  (∀ j : Fin lam.l2,
    T (Sum.inl (Sum.inl ⟨j.1, lt_of_lt_of_le j.2 lam.h12⟩)) < T (Sum.inl (Sum.inr j))) ∧
  (∀ j : Fin lam.l3,
    T (Sum.inl (Sum.inr ⟨j.1, lt_of_lt_of_le j.2 lam.h23⟩)) < T (Sum.inr j))

instance instDecidablePredIsSSYT3 (lam : Partition3) : DecidablePred (IsSSYT3 lam) := by
  intro T
  unfold IsSSYT3
  infer_instance

/-- Finite type of genuine semistandard Young tableaux of shape `λ` with entries in `{0, 1, 2}`. -/
abbrev SSYT3 (lam : Partition3) : Type :=
  { T : YoungCell3 lam → Fin 3 // IsSSYT3 lam T }

/-- Multiplicity of letter `a ∈ Fin 3` in a semistandard Young tableau `T`. -/
def ssytWeight {lam : Partition3} (T : SSYT3 lam) (a : Fin 3) : ℕ :=
  (Finset.univ.filter (fun cell : YoungCell3 lam => T.1 cell = a)).card

/-- Combinatorial three-variable Schur polynomial `s_λ(x₀, x₁, x₂) ∈ ℚ[x₀, x₁, x₂]` defined directly
as the weight generating function over all semistandard Young tableaux `T ∈ SSYT3 λ`. -/
def schurPoly3 (lam : Partition3) : MvPolynomial (Fin 3) ℚ :=
  ∑ T : SSYT3 lam,
    (X 0 : MvPolynomial (Fin 3) ℚ) ^ ssytWeight T 0 *
    (X 1 : MvPolynomial (Fin 3) ℚ) ^ ssytWeight T 1 *
    (X 2 : MvPolynomial (Fin 3) ℚ) ^ ssytWeight T 2

/-- Quadratic complete homogeneous symmetric polynomial
`h₂(x₀, x₁, x₂) = x₀² + x₁² + x₂² + x₀ x₁ + x₀ x₂ + x₁ x₂` (character of `Sym² ℂ³`). -/
def h2Poly3 : MvPolynomial (Fin 3) ℚ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2

/-- Three-variable Vandermonde determinant `Δ(x₀, x₁, x₂) = (x₀ - x₁)(x₀ - x₂)(x₁ - x₂)`. -/
def vandermonde3 : MvPolynomial (Fin 3) ℚ :=
  (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)

/-- Three-variable `S₃`-alternant polynomial
`A_{(m₀, m₁, m₂)}(x₀, x₁, x₂) = ∑_{σ ∈ S₃} sgn(σ) x_{σ(0)}^{m₀} x_{σ(1)}^{m₁} x_{σ(2)}^{m₂}`. -/
def altPoly3 (m0 m1 m2 : ℕ) : MvPolynomial (Fin 3) ℚ :=
  ∑ σ : Equiv.Perm (Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℚ) •
      ((X (σ 0) : MvPolynomial (Fin 3) ℚ) ^ m0 *
       (X (σ 1) : MvPolynomial (Fin 3) ℚ) ^ m1 *
       (X (σ 2) : MvPolynomial (Fin 3) ℚ) ^ m2)

/-! ## 2. Gelfand–Tsetlin Interlacing Parameterization and Exact Bijection with `SSYT3` -/

/-- Three-layer Gelfand–Tsetlin pattern `(m1, m2, n1)` for a three-row partition `λ`:
`λ₂ ≤ m1 ≤ λ₁`, `λ₃ ≤ m2 ≤ λ₂`, and `m2 ≤ n1 ≤ m1`. -/
structure GT3Pattern (lam : Partition3) where
  m1 : ℕ
  m2 : ℕ
  n1 : ℕ
  hm1_lo : lam.l2 ≤ m1
  hm1_hi : m1 ≤ lam.l1
  hm2_lo : lam.l3 ≤ m2
  hm2_hi : m2 ≤ lam.l2
  hn1_lo : m2 ≤ n1
  hn1_hi : n1 ≤ m1
  deriving DecidableEq

@[ext]
lemma GT3Pattern.ext {lam : Partition3} {p q : GT3Pattern lam}
    (h1 : p.m1 = q.m1) (h2 : p.m2 = q.m2) (h3 : p.n1 = q.n1) : p = q := by
  cases p; cases q; subst h1; subst h2; subst h3; rfl

/-- Explicit `Finset (ℕ × ℕ × ℕ)` enumerating all Gelfand–Tsetlin triples `(m1, m2, n1)`. -/
def gt3Finset (lam : Partition3) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (lam.l1 - lam.l2 + 1)).biUnion fun i =>
    (Finset.range (lam.l2 - lam.l3 + 1)).biUnion fun j =>
      (Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1)).image
        (fun k => (lam.l2 + i, lam.l3 + j, lam.l3 + j + k))

lemma mem_gt3Finset_iff (lam : Partition3) (t : ℕ × ℕ × ℕ) :
    t ∈ gt3Finset lam ↔
      lam.l2 ≤ t.1 ∧ t.1 ≤ lam.l1 ∧
      lam.l3 ≤ t.2.1 ∧ t.2.1 ≤ lam.l2 ∧
      t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ t.1 := by
  have h12 := lam.h12
  have h23 := lam.h23
  rcases t with ⟨m1, m2, n1⟩
  simp only [gt3Finset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, hEq⟩
    have e1 : lam.l2 + i = m1 := congr_arg Prod.fst hEq
    have e2 : lam.l3 + j = m2 := congr_arg (fun x => x.2.1) hEq
    have e3 : lam.l3 + j + k = n1 := congr_arg (fun x => x.2.2) hEq
    omega
  · rintro ⟨hm1_lo, hm1_hi, hm2_lo, hm2_hi, hn1_lo, hn1_hi⟩
    refine ⟨m1 - lam.l2, by omega, m2 - lam.l3, by omega, n1 - m2, by omega, ?_⟩
    ext <;> dsimp <;> omega

/-- Equivalence between `GT3Pattern λ` and the `gt3Finset λ` subtype. -/
def gt3EquivSubtype (lam : Partition3) :
    GT3Pattern lam ≃ { t : ℕ × ℕ × ℕ // t ∈ gt3Finset lam } where
  toFun p :=
    ⟨(p.m1, p.m2, p.n1),
      (mem_gt3Finset_iff lam _).mpr
        ⟨p.hm1_lo, p.hm1_hi, p.hm2_lo, p.hm2_hi, p.hn1_lo, p.hn1_hi⟩⟩
  invFun t :=
    let h := (mem_gt3Finset_iff lam t.1).mp t.2
    ⟨t.1.1, t.1.2.1, t.1.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  left_inv _ := by ext <;> rfl
  right_inv t := by
    apply Subtype.ext
    rcases t with ⟨⟨_, _, _⟩, _⟩
    rfl

instance instFintypeGT3Pattern (lam : Partition3) : Fintype (GT3Pattern lam) :=
  Fintype.ofEquiv { t : ℕ × ℕ × ℕ // t ∈ gt3Finset lam } (gt3EquivSubtype lam).symm

/-- Downward-closed filter characterization on `Fin L`: any downward-closed subset `S ⊆ Fin L`
of cardinality `k` coincides with `{c : Fin L | c.1 < k}`. -/
lemma downward_closed_fin_filter_eq {L : ℕ} (P : Fin L → Prop) [DecidablePred P]
    (hdown : ∀ c₁ c₂ : Fin L, c₁ ≤ c₂ → P c₂ → P c₁) :
    let k := (Finset.univ.filter P).card
    Finset.univ.filter P = Finset.univ.filter (fun c : Fin L => c.1 < k) := by
  intro k
  have hk_le : k ≤ L := by
    calc k ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
      _ = L := Fintype.card_fin L
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun c : Fin L => c.1 < k) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_contra hnot
    have hge : k ≤ c.1 := Nat.le_of_not_lt hnot
    let initSeg : Finset (Fin L) := Finset.univ.filter (fun x : Fin L => x.1 ≤ c.1)
    have hinit_sub : initSeg ⊆ Finset.univ.filter P := by
      intro x hx
      simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hdown x c hx hc
    have hcard_le : initSeg.card ≤ k := Finset.card_le_card hinit_sub
    have hinit_card : initSeg.card = c.1 + 1 := by
      let emb : Fin (c.1 + 1) ↪ Fin L :=
        ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 c.2⟩, fun _ _ hij =>
          Fin.ext (by simpa using congr_arg Fin.val hij)⟩
      have himg : Finset.map emb Finset.univ = initSeg := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, initSeg, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          exact Nat.lt_succ_iff.mp i.2
        · intro hx
          exact ⟨⟨x.1, Nat.lt_succ_of_le hx⟩, Fin.ext rfl⟩
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_rhs : (Finset.univ.filter (fun c : Fin L => c.1 < k)).card = k := by
    let emb : Fin k ↪ Fin L :=
      ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩, fun _ _ hij =>
        Fin.ext (by simpa using congr_arg Fin.val hij)⟩
    have himg : Finset.map emb Finset.univ = Finset.univ.filter (fun c : Fin L => c.1 < k) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact i.2
      · intro hx
        exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hcard_rhs]

/-- Tableau filling reconstructed from a Gelfand–Tsetlin pattern `p : GT3Pattern λ`. -/
def gt3ToFill (lam : Partition3) (p : GT3Pattern lam) : YoungCell3 lam → Fin 3
  | Sum.inl (Sum.inl c) =>
      if c.1 < p.n1 then 0 else if c.1 < p.m1 then 1 else 2
  | Sum.inl (Sum.inr c) =>
      if c.1 < p.m2 then 1 else 2
  | Sum.inr _ => 2

lemma gt3ToFill_isSSYT3 (lam : Partition3) (p : GT3Pattern lam) :
    IsSSYT3 lam (gt3ToFill lam p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hc
    change (if c₁.1 < p.n1 then (0 : Fin 3) else if c₁.1 < p.m1 then 1 else 2) ≤
      (if c₂.1 < p.n1 then 0 else if c₂.1 < p.m1 then 1 else 2)
    have hval : c₁.1 ≤ c₂.1 := hc
    split_ifs <;> omega
  · intro c₁ c₂ hc
    change (if c₁.1 < p.m2 then (1 : Fin 3) else 2) ≤ (if c₂.1 < p.m2 then 1 else 2)
    have hval : c₁.1 ≤ c₂.1 := hc
    split_ifs <;> omega
  · intro _ _ _
    exact le_rfl
  · intro j
    change (if j.1 < p.n1 then (0 : Fin 3) else if j.1 < p.m1 then 1 else 2) <
      (if j.1 < p.m2 then 1 else 2)
    have hj_m1 : j.1 < p.m1 := lt_of_lt_of_le j.2 p.hm1_lo
    have hm2_n1 := p.hn1_lo
    split_ifs <;> omega
  · intro j
    change (if j.1 < p.m2 then (1 : Fin 3) else 2) < (2 : Fin 3)
    have hj_m2 : j.1 < p.m2 := lt_of_lt_of_le j.2 p.hm2_lo
    simp [hj_m2]

/-- Map from `SSYT3 λ` to `GT3Pattern λ` by counting `{0}` and `{0, 1}` entries per row. -/
def ssyt3ToGT3 (lam : Partition3) (T : SSYT3 lam) : GT3Pattern lam := by
  let S_n1 := Finset.univ.filter (fun c : Fin lam.l1 => T.1 (Sum.inl (Sum.inl c)) ≤ 0)
  let S_m1 := Finset.univ.filter (fun c : Fin lam.l1 => T.1 (Sum.inl (Sum.inl c)) ≤ 1)
  let S_m2 := Finset.univ.filter (fun c : Fin lam.l2 => T.1 (Sum.inl (Sum.inr c)) ≤ 1)
  have hrow0 := T.2.1
  have hrow1 := T.2.2.1
  have hcol01 := T.2.2.2.2.1
  have hcol12 := T.2.2.2.2.2
  have eq_n1 : S_n1 = Finset.univ.filter (fun c : Fin lam.l1 => c.1 < S_n1.card) :=
    downward_closed_fin_filter_eq _ fun c₁ c₂ hc h2 => le_trans (hrow0 c₁ c₂ hc) h2
  have eq_m1 : S_m1 = Finset.univ.filter (fun c : Fin lam.l1 => c.1 < S_m1.card) :=
    downward_closed_fin_filter_eq _ fun c₁ c₂ hc h2 => le_trans (hrow0 c₁ c₂ hc) h2
  have eq_m2 : S_m2 = Finset.univ.filter (fun c : Fin lam.l2 => c.1 < S_m2.card) :=
    downward_closed_fin_filter_eq _ fun c₁ c₂ hc h2 => le_trans (hrow1 c₁ c₂ hc) h2
  refine
    { m1 := S_m1.card
      m2 := S_m2.card
      n1 := S_n1.card
      hm1_lo := ?_
      hm1_hi := le_trans (Finset.card_filter_le _ _) (by simp)
      hm2_lo := ?_
      hm2_hi := le_trans (Finset.card_filter_le _ _) (by simp)
      hn1_lo := ?_
      hn1_hi := Finset.card_le_card fun c hc => by
        simp only [S_n1, S_m1, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        omega }
  · by_contra hnot
    have hlt : S_m1.card < lam.l2 := Nat.lt_of_not_le hnot
    let j : Fin lam.l2 := ⟨S_m1.card, hlt⟩
    let c0 : Fin lam.l1 := ⟨j.1, lt_of_lt_of_le j.2 lam.h12⟩
    have hc0_not : c0 ∉ S_m1 := by rw [eq_m1]; simp [c0, j]
    have hge2 : ¬T.1 (Sum.inl (Sum.inl c0)) ≤ 1 := by simpa [S_m1] using hc0_not
    have hstrict := hcol01 j
    have hv1 := (T.1 (Sum.inl (Sum.inr j))).2
    change (T.1 (Sum.inl (Sum.inl c0))).1 < (T.1 (Sum.inl (Sum.inr j))).1 at hstrict
    change ¬(T.1 (Sum.inl (Sum.inl c0))).1 ≤ 1 at hge2
    omega
  · by_contra hnot
    have hlt : S_m2.card < lam.l3 := Nat.lt_of_not_le hnot
    let j : Fin lam.l3 := ⟨S_m2.card, hlt⟩
    let c1 : Fin lam.l2 := ⟨j.1, lt_of_lt_of_le j.2 lam.h23⟩
    have hc1_not : c1 ∉ S_m2 := by rw [eq_m2]; simp [c1, j]
    have hge2 : ¬T.1 (Sum.inl (Sum.inr c1)) ≤ 1 := by simpa [S_m2] using hc1_not
    have hstrict := hcol12 j
    have hv2 := (T.1 (Sum.inr j)).2
    change (T.1 (Sum.inl (Sum.inr c1))).1 < (T.1 (Sum.inr j)).1 at hstrict
    change ¬(T.1 (Sum.inl (Sum.inr c1))).1 ≤ 1 at hge2
    omega
  · by_contra hnot
    have hlt : S_n1.card < S_m2.card := Nat.lt_of_not_le hnot
    have hm2_le : S_m2.card ≤ lam.l2 := le_trans (Finset.card_filter_le _ _) (by simp)
    let j : Fin lam.l2 := ⟨S_n1.card, lt_of_lt_of_le hlt hm2_le⟩
    let c0 : Fin lam.l1 := ⟨j.1, lt_of_lt_of_le j.2 lam.h12⟩
    have hj_in : j ∈ S_m2 := by rw [eq_m2]; simp [j, hlt]
    have hc0_not : c0 ∉ S_n1 := by rw [eq_n1]; simp [c0, j]
    have hle1 : T.1 (Sum.inl (Sum.inr j)) ≤ 1 := by simpa [S_m2] using hj_in
    have hnot0 : ¬T.1 (Sum.inl (Sum.inl c0)) ≤ 0 := by simpa [S_n1] using hc0_not
    have hstrict := hcol01 j
    change (T.1 (Sum.inl (Sum.inl c0))).1 < (T.1 (Sum.inl (Sum.inr j))).1 at hstrict
    change (T.1 (Sum.inl (Sum.inr j))).1 ≤ 1 at hle1
    change ¬(T.1 (Sum.inl (Sum.inl c0))).1 ≤ 0 at hnot0
    omega

/-- Exact combinatorial bijection between semistandard Young tableaux `SSYT3 λ` and
Gelfand–Tsetlin patterns `GT3Pattern λ`. -/
def ssyt3EquivGT3 (lam : Partition3) : SSYT3 lam ≃ GT3Pattern lam where
  toFun := ssyt3ToGT3 lam
  invFun p := ⟨gt3ToFill lam p, gt3ToFill_isSSYT3 lam p⟩
  left_inv T := by
    apply Subtype.ext
    funext cell
    let p := ssyt3ToGT3 lam T
    let S_n1 := Finset.univ.filter (fun c : Fin lam.l1 => T.1 (Sum.inl (Sum.inl c)) ≤ 0)
    let S_m1 := Finset.univ.filter (fun c : Fin lam.l1 => T.1 (Sum.inl (Sum.inl c)) ≤ 1)
    let S_m2 := Finset.univ.filter (fun c : Fin lam.l2 => T.1 (Sum.inl (Sum.inr c)) ≤ 1)
    have eq_n1 : S_n1 = Finset.univ.filter (fun c : Fin lam.l1 => c.1 < p.n1) :=
      downward_closed_fin_filter_eq _ fun c₁ c₂ hc h2 => le_trans (T.2.1 c₁ c₂ hc) h2
    have eq_m1 : S_m1 = Finset.univ.filter (fun c : Fin lam.l1 => c.1 < p.m1) :=
      downward_closed_fin_filter_eq _ fun c₁ c₂ hc h2 => le_trans (T.2.1 c₁ c₂ hc) h2
    have eq_m2 : S_m2 = Finset.univ.filter (fun c : Fin lam.l2 => c.1 < p.m2) :=
      downward_closed_fin_filter_eq _ fun c₁ c₂ hc h2 => le_trans (T.2.2.1 c₁ c₂ hc) h2
    rcases cell with (c0 | c1) | c2
    · change (if c0.1 < p.n1 then (0 : Fin 3) else if c0.1 < p.m1 then 1 else 2) =
        T.1 (Sum.inl (Sum.inl c0))
      have hn1_iff : T.1 (Sum.inl (Sum.inl c0)) ≤ 0 ↔ c0.1 < p.n1 := by
        have := Finset.ext_iff.mp eq_n1 c0
        simpa [S_n1] using this
      have hm1_iff : T.1 (Sum.inl (Sum.inl c0)) ≤ 1 ↔ c0.1 < p.m1 := by
        have := Finset.ext_iff.mp eq_m1 c0
        simpa [S_m1] using this
      have hv := (T.1 (Sum.inl (Sum.inl c0))).2
      apply Fin.ext
      by_cases h0 : c0.1 < p.n1
      · have hle0 := hn1_iff.mpr h0
        change (T.1 (Sum.inl (Sum.inl c0))).1 ≤ 0 at hle0
        simp [h0]; omega
      · by_cases h1 : c0.1 < p.m1
        · have hle1 := hm1_iff.mpr h1
          have hgt0 : ¬(T.1 (Sum.inl (Sum.inl c0))).1 ≤ 0 := fun h => h0 (hn1_iff.mp h)
          change (T.1 (Sum.inl (Sum.inl c0))).1 ≤ 1 at hle1
          simp [h0, h1]; omega
        · have hgt1 : ¬(T.1 (Sum.inl (Sum.inl c0))).1 ≤ 1 := fun h => h1 (hm1_iff.mp h)
          simp [h0, h1]; omega
    · change (if c1.1 < p.m2 then (1 : Fin 3) else 2) = T.1 (Sum.inl (Sum.inr c1))
      have hm2_iff : T.1 (Sum.inl (Sum.inr c1)) ≤ 1 ↔ c1.1 < p.m2 := by
        have := Finset.ext_iff.mp eq_m2 c1
        simpa [S_m2] using this
      have hcol01 := T.2.2.2.2.1 c1
      have hv := (T.1 (Sum.inl (Sum.inr c1))).2
      change (T.1 (Sum.inl (Sum.inl _))).1 < (T.1 (Sum.inl (Sum.inr c1))).1 at hcol01
      apply Fin.ext
      by_cases h1 : c1.1 < p.m2
      · have hle1 := hm2_iff.mpr h1
        change (T.1 (Sum.inl (Sum.inr c1))).1 ≤ 1 at hle1
        simp [h1]; omega
      · have hgt1 : ¬(T.1 (Sum.inl (Sum.inr c1))).1 ≤ 1 := fun h => h1 (hm2_iff.mp h)
        simp [h1]; omega
    · change (2 : Fin 3) = T.1 (Sum.inr c2)
      let c1 : Fin lam.l2 := ⟨c2.1, lt_of_lt_of_le c2.2 lam.h23⟩
      have h01 := T.2.2.2.2.1 c1
      have h12 := T.2.2.2.2.2 c2
      have hv := (T.1 (Sum.inr c2)).2
      change (T.1 (Sum.inl (Sum.inl _))).1 < (T.1 (Sum.inl (Sum.inr c1))).1 at h01
      change (T.1 (Sum.inl (Sum.inr c1))).1 < (T.1 (Sum.inr c2)).1 at h12
      apply Fin.ext
      change 2 = (T.1 (Sum.inr c2)).1
      omega
  right_inv p := by
    have hcard_lt : ∀ (L k : ℕ), k ≤ L →
        (Finset.univ.filter (fun c : Fin L => c.1 < k)).card = k := by
      intro L k hk
      let emb : Fin k ↪ Fin L :=
        ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hk⟩, fun _ _ hij =>
          Fin.ext (by simpa using congr_arg Fin.val hij)⟩
      have himg : Finset.map emb Finset.univ = Finset.univ.filter (fun c : Fin L => c.1 < k) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    ext
    · change (Finset.univ.filter (fun c : Fin lam.l1 =>
          gt3ToFill lam p (Sum.inl (Sum.inl c)) ≤ 1)).card = p.m1
      have hfilt : Finset.univ.filter (fun c : Fin lam.l1 =>
          gt3ToFill lam p (Sum.inl (Sum.inl c)) ≤ 1) =
          Finset.univ.filter (fun c : Fin lam.l1 => c.1 < p.m1) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [gt3ToFill]
        have hn1_m1 := p.hn1_hi
        split_ifs <;> omega
      rw [hfilt, hcard_lt lam.l1 p.m1 p.hm1_hi]
    · change (Finset.univ.filter (fun c : Fin lam.l2 =>
          gt3ToFill lam p (Sum.inl (Sum.inr c)) ≤ 1)).card = p.m2
      have hfilt : Finset.univ.filter (fun c : Fin lam.l2 =>
          gt3ToFill lam p (Sum.inl (Sum.inr c)) ≤ 1) =
          Finset.univ.filter (fun c : Fin lam.l2 => c.1 < p.m2) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [gt3ToFill]
        split_ifs <;> omega
      rw [hfilt, hcard_lt lam.l2 p.m2 p.hm2_hi]
    · change (Finset.univ.filter (fun c : Fin lam.l1 =>
          gt3ToFill lam p (Sum.inl (Sum.inl c)) ≤ 0)).card = p.n1
      have hfilt : Finset.univ.filter (fun c : Fin lam.l1 =>
          gt3ToFill lam p (Sum.inl (Sum.inl c)) ≤ 0) =
          Finset.univ.filter (fun c : Fin lam.l1 => c.1 < p.n1) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [gt3ToFill]
        split_ifs <;> omega
      rw [hfilt, hcard_lt lam.l1 p.n1 (le_trans p.hn1_hi p.hm1_hi)]

private lemma card_fin_interval (L lo hi : ℕ) (hhi : hi ≤ L) :
    (Finset.univ.filter (fun c : Fin L => lo ≤ c.1 ∧ c.1 < hi)).card = hi - lo := by
  by_cases hle : lo ≤ hi
  · let emb : Fin (hi - lo) ↪ Fin L :=
      ⟨fun i => ⟨lo + i.1, by omega⟩, fun _ _ hij =>
        Fin.ext (by
          have hv := congr_arg Fin.val hij
          dsimp at hv
          omega)⟩
    have himg : Finset.map emb Finset.univ =
        Finset.univ.filter (fun c : Fin L => lo ≤ c.1 ∧ c.1 < hi) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        change lo ≤ lo + i.1 ∧ lo + i.1 < hi
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨⟨x.1 - lo, by omega⟩, Fin.ext ?_⟩
        change lo + (x.1 - lo) = x.1
        omega
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hempty : Finset.univ.filter (fun c : Fin L => lo ≤ c.1 ∧ c.1 < hi) = ∅ := by
      ext x; simp; omega
    rw [hempty, Finset.card_empty]
    omega

lemma ssytWeight_gt3 (lam : Partition3) (p : GT3Pattern lam) :
    let T : SSYT3 lam := (ssyt3EquivGT3 lam).symm p
    ssytWeight T 0 = p.n1 ∧
      ssytWeight T 1 = p.m1 + p.m2 - p.n1 ∧
      ssytWeight T 2 = lam.size - (p.m1 + p.m2) := by
  intro T
  have hsum_card : ∀ a : Fin 3,
      ssytWeight T a =
        (Finset.univ.filter (fun c : Fin lam.l1 => gt3ToFill lam p (Sum.inl (Sum.inl c)) = a)).card +
        (Finset.univ.filter (fun c : Fin lam.l2 => gt3ToFill lam p (Sum.inl (Sum.inr c)) = a)).card +
        (Finset.univ.filter (fun c : Fin lam.l3 => gt3ToFill lam p (Sum.inr c) = a)).card := by
    intro a
    dsimp [ssytWeight, T, ssyt3EquivGT3]
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  have hn1_m1 := p.hn1_hi
  have hm2_n1 := p.hn1_lo
  have hm1_l1 := p.hm1_hi
  have hm2_l2 := p.hm2_hi
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_card 0]
    have h0_0 : Finset.univ.filter (fun c : Fin lam.l1 =>
        gt3ToFill lam p (Sum.inl (Sum.inl c)) = 0) =
        Finset.univ.filter (fun c : Fin lam.l1 => 0 ≤ c.1 ∧ c.1 < p.n1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [gt3ToFill]
      split_ifs <;> omega
    have h0_1 : Finset.univ.filter (fun c : Fin lam.l2 =>
        gt3ToFill lam p (Sum.inl (Sum.inr c)) = 0) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      dsimp only [gt3ToFill]
      split_ifs <;> decide
    have h0_2 : Finset.univ.filter (fun c : Fin lam.l3 =>
        gt3ToFill lam p (Sum.inr c) = 0) = ∅ := by
      ext c; simp [gt3ToFill]
    rw [h0_0, h0_1, h0_2, card_fin_interval lam.l1 0 p.n1 (le_trans hn1_m1 hm1_l1)]
    simp
  · rw [hsum_card 1]
    have h1_0 : Finset.univ.filter (fun c : Fin lam.l1 =>
        gt3ToFill lam p (Sum.inl (Sum.inl c)) = 1) =
        Finset.univ.filter (fun c : Fin lam.l1 => p.n1 ≤ c.1 ∧ c.1 < p.m1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [gt3ToFill]
      split_ifs <;> omega
    have h1_1 : Finset.univ.filter (fun c : Fin lam.l2 =>
        gt3ToFill lam p (Sum.inl (Sum.inr c)) = 1) =
        Finset.univ.filter (fun c : Fin lam.l2 => 0 ≤ c.1 ∧ c.1 < p.m2) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [gt3ToFill]
      split_ifs <;> omega
    have h1_2 : Finset.univ.filter (fun c : Fin lam.l3 =>
        gt3ToFill lam p (Sum.inr c) = 1) = ∅ := by
      ext c; simp [gt3ToFill]
    rw [h1_0, h1_1, h1_2, card_fin_interval lam.l1 p.n1 p.m1 hm1_l1,
      card_fin_interval lam.l2 0 p.m2 hm2_l2, Finset.card_empty]
    omega
  · rw [hsum_card 2]
    have h2_0 : Finset.univ.filter (fun c : Fin lam.l1 =>
        gt3ToFill lam p (Sum.inl (Sum.inl c)) = 2) =
        Finset.univ.filter (fun c : Fin lam.l1 => p.m1 ≤ c.1 ∧ c.1 < lam.l1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [gt3ToFill]
      have hc2 := c.2
      split_ifs <;> omega
    have h2_1 : Finset.univ.filter (fun c : Fin lam.l2 =>
        gt3ToFill lam p (Sum.inl (Sum.inr c)) = 2) =
        Finset.univ.filter (fun c : Fin lam.l2 => p.m2 ≤ c.1 ∧ c.1 < lam.l2) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [gt3ToFill]
      have hc2 := c.2
      split_ifs <;> omega
    have h2_2 : (Finset.univ.filter (fun c : Fin lam.l3 =>
        gt3ToFill lam p (Sum.inr c) = 2)).card = lam.l3 := by
      simp [gt3ToFill]
    rw [h2_0, h2_1, h2_2, card_fin_interval lam.l1 p.m1 lam.l1 le_rfl,
      card_fin_interval lam.l2 p.m2 lam.l2 le_rfl]
    dsimp [Partition3.size]
    omega

/-- Evaluation of any function summed over `GT3Pattern λ` as a three-fold `Finset.range` sum. -/
lemma sum_gt3Pattern_eq_triple_range {M : Type*} [AddCommMonoid M]
    (lam : Partition3) (f : ℕ → ℕ → ℕ → M) :
    (∑ p : GT3Pattern lam, f p.m1 p.m2 p.n1) =
      ∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
        ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
          ∑ k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1),
            f (lam.l2 + i) (lam.l3 + j) (lam.l3 + j + k) := by
  rw [← Equiv.sum_comp (gt3EquivSubtype lam).symm]
  have hsub : (∑ t : { t : ℕ × ℕ × ℕ // t ∈ gt3Finset lam },
      f ((gt3EquivSubtype lam).symm t).m1 ((gt3EquivSubtype lam).symm t).m2
        ((gt3EquivSubtype lam).symm t).n1) =
      ∑ t ∈ gt3Finset lam, f t.1 t.2.1 t.2.2 := by
    simpa [gt3EquivSubtype] using
      (Finset.sum_coe_sort (gt3Finset lam) (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2))
  rw [hsub]
  dsimp [gt3Finset]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_image]
      intro k₁ _ k₂ _ hEq
      have h3 := congr_arg (fun x : ℕ × ℕ × ℕ => x.2.2) hEq
      dsimp at h3
      omega
    · intro j₁ _ j₂ _ hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨k₁, _, rfl⟩
      rcases ht₂ with ⟨k₂, _, hEq⟩
      have h2 := congr_arg (fun x : ℕ × ℕ × ℕ => x.2.1) hEq
      dsimp at h2
      omega
  · intro i₁ _ i₂ _ hi
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, _, k₁, _, rfl⟩
    rcases ht₂ with ⟨j₂, _, k₂, _, hEq⟩
    have h1 := congr_arg Prod.fst hEq
    dsimp at h1
    omega

/-! ## 3. Universal Bialternant Identity and Universal `GL₃` Weyl Dimension Formula -/

/-- Homogeneous geometric telescoping sum in any commutative ring:
`(u - v) * ∑_{k=0}^d u^{a + k} v^{d - k} = u^{a + d + 1} - u^a v^{d + 1}`. -/
private lemma geom_telescope_add {R : Type*} [CommRing R] (u v : R) (a : ℕ) :
    ∀ d : ℕ,
      (u - v) * (∑ k ∈ Finset.range (d + 1), u ^ (a + k) * v ^ (d - k)) =
        u ^ (a + d + 1) - u ^ a * v ^ (d + 1)
  | 0 => by simp; ring
  | d + 1 => by
      rw [Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range (d + 1), u ^ (a + k) * v ^ (d + 1 - k) =
          v * ∑ k ∈ Finset.range (d + 1), u ^ (a + k) * v ^ (d - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : d + 1 - k = (d - k) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hsplit, mul_add]
      have ih := geom_telescope_add u v a d
      have hleft : (u - v) * (v * ∑ k ∈ Finset.range (d + 1), u ^ (a + k) * v ^ (d - k)) =
          v * ((u - v) * ∑ k ∈ Finset.range (d + 1), u ^ (a + k) * v ^ (d - k)) := by ring
      rw [hleft, ih, Nat.sub_self, pow_zero]
      simp only [pow_succ, pow_add]
      ring

/-- Explicit 6-term expansion of the `S₃`-alternant `altPoly3 m0 m1 m2`. -/
lemma altPoly3_explicit (m0 m1 m2 : ℕ) :
    altPoly3 m0 m1 m2 =
      (X 0 : MvPolynomial (Fin 3) ℚ) ^ m0 * X 1 ^ m1 * X 2 ^ m2 -
      X 0 ^ m0 * X 2 ^ m1 * X 1 ^ m2 -
      X 1 ^ m0 * X 0 ^ m1 * X 2 ^ m2 +
      X 1 ^ m0 * X 2 ^ m1 * X 0 ^ m2 +
      X 2 ^ m0 * X 0 ^ m1 * X 1 ^ m2 -
      X 2 ^ m0 * X 1 ^ m1 * X 0 ^ m2 := by
  dsimp [altPoly3]
  let σ0 : Equiv.Perm (Fin 3) := 1
  let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let σ4 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let σ5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {σ0, σ1, σ2, σ3, σ4, σ5} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs0 : Equiv.Perm.sign σ0 = 1 := by decide
  have hs1 : Equiv.Perm.sign σ1 = -1 := by decide
  have hs2 : Equiv.Perm.sign σ2 = -1 := by decide
  have hs3 : Equiv.Perm.sign σ3 = 1 := by decide
  have hs4 : Equiv.Perm.sign σ4 = 1 := by decide
  have hs5 : Equiv.Perm.sign σ5 = -1 := by decide
  have hv0 : (σ0 0, σ0 1, σ0 2) = (0, 1, 2) := by decide
  have hv1 : (σ1 0, σ1 1, σ1 2) = (0, 2, 1) := by decide
  have hv2 : (σ2 0, σ2 1, σ2 2) = (1, 0, 2) := by decide
  have hv3 : (σ3 0, σ3 1, σ3 2) = (1, 2, 0) := by decide
  have hv4 : (σ4 0, σ4 1, σ4 2) = (2, 0, 1) := by decide
  have hv5 : (σ5 0, σ5 1, σ5 2) = (2, 1, 0) := by decide
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  rw [(Prod.mk.inj hv0).1, (Prod.mk.inj (Prod.mk.inj hv0).2).1, (Prod.mk.inj (Prod.mk.inj hv0).2).2]
  rw [(Prod.mk.inj hv1).1, (Prod.mk.inj (Prod.mk.inj hv1).2).1, (Prod.mk.inj (Prod.mk.inj hv1).2).2]
  rw [(Prod.mk.inj hv2).1, (Prod.mk.inj (Prod.mk.inj hv2).2).1, (Prod.mk.inj (Prod.mk.inj hv2).2).2]
  rw [(Prod.mk.inj hv3).1, (Prod.mk.inj (Prod.mk.inj hv3).2).1, (Prod.mk.inj (Prod.mk.inj hv3).2).2]
  rw [(Prod.mk.inj hv4).1, (Prod.mk.inj (Prod.mk.inj hv4).2).1, (Prod.mk.inj (Prod.mk.inj hv4).2).2]
  rw [(Prod.mk.inj hv5).1, (Prod.mk.inj (Prod.mk.inj hv5).2).1, (Prod.mk.inj (Prod.mk.inj hv5).2).2]
  push_cast
  simp only [one_smul, neg_smul]
  ring

/-- **Universal Bialternant Theorem (`Δ · s_λ = A_{λ + (2, 1, 0)}`)**:
For **every** three-row partition `λ = (λ₁, λ₂, λ₃)`, the combinatorial SSYT Schur polynomial
satisfies `vandermonde3 * schurPoly3 λ = altPoly3 (λ₁ + 2) (λ₂ + 1) λ₃`. -/
theorem vandermonde3_mul_schurPoly3 (lam : Partition3) :
    vandermonde3 * schurPoly3 lam = altPoly3 (lam.l1 + 2) (lam.l2 + 1) lam.l3 := by
  let x0 : MvPolynomial (Fin 3) ℚ := X 0
  let x1 : MvPolynomial (Fin 3) ℚ := X 1
  let x2 : MvPolynomial (Fin 3) ℚ := X 2
  have h12 := lam.h12
  have h23 := lam.h23
  dsimp [schurPoly3]
  rw [← Equiv.sum_comp (ssyt3EquivGT3 lam).symm]
  have hterm : ∀ p : GT3Pattern lam,
      x0 ^ ssytWeight ((ssyt3EquivGT3 lam).symm p) 0 *
      x1 ^ ssytWeight ((ssyt3EquivGT3 lam).symm p) 1 *
      x2 ^ ssytWeight ((ssyt3EquivGT3 lam).symm p) 2 =
      x0 ^ p.n1 * x1 ^ (p.m1 + p.m2 - p.n1) * x2 ^ (lam.size - (p.m1 + p.m2)) := fun p => by
    rcases ssytWeight_gt3 lam p with ⟨w0, w1, w2⟩
    rw [w0, w1, w2]
  change vandermonde3 * (∑ p : GT3Pattern lam,
      x0 ^ ssytWeight ((ssyt3EquivGT3 lam).symm p) 0 *
      x1 ^ ssytWeight ((ssyt3EquivGT3 lam).symm p) 1 *
      x2 ^ ssytWeight ((ssyt3EquivGT3 lam).symm p) 2) = _
  simp_rw [hterm]
  rw [sum_gt3Pattern_eq_triple_range lam
    (fun m1 m2 n1 => x0 ^ n1 * x1 ^ (m1 + m2 - n1) * x2 ^ (lam.size - (m1 + m2)))]
  have hstep1 :
      (x0 - x1) *
        (∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
          ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
            ∑ k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1),
              x0 ^ (lam.l3 + j + k) *
              x1 ^ ((lam.l2 + i) + (lam.l3 + j) - (lam.l3 + j + k)) *
              x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j)))) =
      (∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
        x0 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) *
      (∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
        x1 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) -
      (∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
        x1 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) *
      (∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
        x0 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) := by
    rw [Finset.mul_sum]
    have hinner_ij :
        ∀ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
        ∀ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
          (x0 - x1) *
            (∑ k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1),
              x0 ^ (lam.l3 + j + k) *
              x1 ^ ((lam.l2 + i) + (lam.l3 + j) - (lam.l3 + j + k)) *
              x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j)))) =
          (x0 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) *
            (x1 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) -
          (x1 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) *
            (x0 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) := by
      intro i hi j hj
      have hi_le : i ≤ lam.l1 - lam.l2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_le : j ≤ lam.l2 - lam.l3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let d := (lam.l2 + i) - (lam.l3 + j)
      have hd_eq : lam.l3 + j + d = lam.l2 + i := by dsimp [d]; omega
      have hexp1 : ∀ k ∈ Finset.range (d + 1),
          x0 ^ (lam.l3 + j + k) *
            x1 ^ ((lam.l2 + i) + (lam.l3 + j) - (lam.l3 + j + k)) *
            x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j))) =
          (x0 ^ (lam.l3 + j + k) * x1 ^ (d - k)) *
            (x1 ^ (lam.l3 + j) * x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j)))) := by
        intro k hk
        have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have he1 : (lam.l2 + i) + (lam.l3 + j) - (lam.l3 + j + k) = (d - k) + (lam.l3 + j) := by
          dsimp [d]; omega
        rw [he1, pow_add]
        ring
      change (x0 - x1) * (∑ k ∈ Finset.range (d + 1), _) = _
      rw [Finset.sum_congr rfl hexp1, ← Finset.sum_mul, ← mul_assoc,
        geom_telescope_add x0 x1 (lam.l3 + j) d]
      have ha1 : lam.l3 + j + d + 1 = lam.l2 + 1 + i := by omega
      have ha2 : d + 1 + (lam.l3 + j) = lam.l2 + 1 + i := by omega
      have hx2_split : x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j))) =
          x2 ^ ((lam.l1 - lam.l2) - i) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j)) := by
        rw [← pow_add]
        congr 1
        dsimp [Partition3.size]; omega
      rw [ha1, hx2_split]
      calc (x0 ^ (lam.l2 + 1 + i) - x0 ^ (lam.l3 + j) * x1 ^ (d + 1)) *
            (x1 ^ (lam.l3 + j) * (x2 ^ (lam.l1 - lam.l2 - i) * x2 ^ (lam.l3 + (lam.l2 - lam.l3 - j))))
          = x0 ^ (lam.l2 + 1 + i) * x2 ^ (lam.l1 - lam.l2 - i) *
              (x1 ^ (lam.l3 + j) * x2 ^ (lam.l3 + (lam.l2 - lam.l3 - j))) -
            (x1 ^ (d + 1) * x1 ^ (lam.l3 + j)) * x2 ^ (lam.l1 - lam.l2 - i) *
              (x0 ^ (lam.l3 + j) * x2 ^ (lam.l3 + (lam.l2 - lam.l3 - j))) := by ring
        _ = _ := by rw [← pow_add, ha2]
    have hpull : ∀ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
        (x0 - x1) * ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
          ∑ k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1),
            x0 ^ (lam.l3 + j + k) *
            x1 ^ ((lam.l2 + i) + (lam.l3 + j) - (lam.l3 + j + k)) *
            x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j))) =
        ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
          ((x0 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) *
            (x1 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) -
           (x1 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) *
            (x0 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j)))) := by
      intro i hi
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => hinner_ij i hi j hj
    rw [Finset.sum_congr rfl hpull]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have htel_i : ∀ u : MvPolynomial (Fin 3) ℚ,
      (u - x2) * (∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
        u ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)) =
      u ^ (lam.l1 + 2) - u ^ (lam.l2 + 1) * x2 ^ (lam.l1 - lam.l2 + 1) := fun u => by
    rw [geom_telescope_add u x2 (lam.l2 + 1) (lam.l1 - lam.l2)]
    have he : lam.l2 + 1 + (lam.l1 - lam.l2) + 1 = lam.l1 + 2 := by omega
    rw [he]
  have htel_j : ∀ u : MvPolynomial (Fin 3) ℚ,
      (u - x2) * (∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
        u ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) =
      u ^ (lam.l2 + 1) * x2 ^ lam.l3 - u ^ lam.l3 * x2 ^ (lam.l2 + 1) := fun u => by
    have hpull_x2 : (∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
        u ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))) =
        (∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
          u ^ (lam.l3 + j) * x2 ^ ((lam.l2 - lam.l3) - j)) * x2 ^ lam.l3 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    rw [hpull_x2, ← mul_assoc, geom_telescope_add u x2 lam.l3 (lam.l2 - lam.l3)]
    have he1 : lam.l3 + (lam.l2 - lam.l3) + 1 = lam.l2 + 1 := by omega
    have he2 : (lam.l2 - lam.l3 + 1) + lam.l3 = lam.l2 + 1 := by omega
    rw [he1]
    calc (u ^ (lam.l2 + 1) - u ^ lam.l3 * x2 ^ (lam.l2 - lam.l3 + 1)) * x2 ^ lam.l3
        = u ^ (lam.l2 + 1) * x2 ^ lam.l3 -
            u ^ lam.l3 * (x2 ^ (lam.l2 - lam.l3 + 1) * x2 ^ lam.l3) := by ring
      _ = u ^ (lam.l2 + 1) * x2 ^ lam.l3 - u ^ lam.l3 * x2 ^ (lam.l2 + 1) := by
          rw [← pow_add, he2]
  let S := ∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
    ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
      ∑ k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1),
        x0 ^ (lam.l3 + j + k) *
        x1 ^ ((lam.l2 + i) + (lam.l3 + j) - (lam.l3 + j + k)) *
        x2 ^ (lam.size - ((lam.l2 + i) + (lam.l3 + j)))
  change vandermonde3 * S = _
  have hvand : vandermonde3 * S = (x0 - x2) * (x1 - x2) * ((x0 - x1) * S) := by
    dsimp [vandermonde3, x0, x1, x2]; ring
  rw [hvand, hstep1, mul_sub]
  let A0 := ∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
    x0 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)
  let B1 := ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
    x1 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))
  let A1 := ∑ i ∈ Finset.range (lam.l1 - lam.l2 + 1),
    x1 ^ (lam.l2 + 1 + i) * x2 ^ ((lam.l1 - lam.l2) - i)
  let B0 := ∑ j ∈ Finset.range (lam.l2 - lam.l3 + 1),
    x0 ^ (lam.l3 + j) * x2 ^ (lam.l3 + ((lam.l2 - lam.l3) - j))
  change (x0 - x2) * (x1 - x2) * (A0 * B1) - (x0 - x2) * (x1 - x2) * (A1 * B0) = _
  have h_rearrange1 : (x0 - x2) * (x1 - x2) * (A0 * B1) = ((x0 - x2) * A0) * ((x1 - x2) * B1) := by
    ring
  have h_rearrange2 : (x0 - x2) * (x1 - x2) * (A1 * B0) = ((x1 - x2) * A1) * ((x0 - x2) * B0) := by
    ring
  rw [h_rearrange1, h_rearrange2, htel_i x0, htel_j x1, htel_i x1, htel_j x0, altPoly3_explicit]
  change (x0 ^ (lam.l1 + 2) - x0 ^ (lam.l2 + 1) * x2 ^ (lam.l1 - lam.l2 + 1)) *
      (x1 ^ (lam.l2 + 1) * x2 ^ lam.l3 - x1 ^ lam.l3 * x2 ^ (lam.l2 + 1)) -
    (x1 ^ (lam.l1 + 2) - x1 ^ (lam.l2 + 1) * x2 ^ (lam.l1 - lam.l2 + 1)) *
      (x0 ^ (lam.l2 + 1) * x2 ^ lam.l3 - x0 ^ lam.l3 * x2 ^ (lam.l2 + 1)) =
    x0 ^ (lam.l1 + 2) * x1 ^ (lam.l2 + 1) * x2 ^ lam.l3 -
      x0 ^ (lam.l1 + 2) * x2 ^ (lam.l2 + 1) * x1 ^ lam.l3 -
      x1 ^ (lam.l1 + 2) * x0 ^ (lam.l2 + 1) * x2 ^ lam.l3 +
      x1 ^ (lam.l1 + 2) * x2 ^ (lam.l2 + 1) * x0 ^ lam.l3 +
      x2 ^ (lam.l1 + 2) * x0 ^ (lam.l2 + 1) * x1 ^ lam.l3 -
      x2 ^ (lam.l1 + 2) * x1 ^ (lam.l2 + 1) * x0 ^ lam.l3
  have hexp_mid : x2 ^ (lam.l1 - lam.l2 + 1) * x2 ^ (lam.l2 + 1) = x2 ^ (lam.l1 + 2) := by
    rw [← pow_add]
    congr 1
    omega
  calc (x0 ^ (lam.l1 + 2) - x0 ^ (lam.l2 + 1) * x2 ^ (lam.l1 - lam.l2 + 1)) *
        (x1 ^ (lam.l2 + 1) * x2 ^ lam.l3 - x1 ^ lam.l3 * x2 ^ (lam.l2 + 1)) -
      (x1 ^ (lam.l1 + 2) - x1 ^ (lam.l2 + 1) * x2 ^ (lam.l1 - lam.l2 + 1)) *
        (x0 ^ (lam.l2 + 1) * x2 ^ lam.l3 - x0 ^ lam.l3 * x2 ^ (lam.l2 + 1))
      = x0 ^ (lam.l1 + 2) * x1 ^ (lam.l2 + 1) * x2 ^ lam.l3 -
          x0 ^ (lam.l1 + 2) * x2 ^ (lam.l2 + 1) * x1 ^ lam.l3 -
          x1 ^ (lam.l1 + 2) * x0 ^ (lam.l2 + 1) * x2 ^ lam.l3 +
          x1 ^ (lam.l1 + 2) * x2 ^ (lam.l2 + 1) * x0 ^ lam.l3 +
          (x2 ^ (lam.l1 - lam.l2 + 1) * x2 ^ (lam.l2 + 1)) * x0 ^ (lam.l2 + 1) * x1 ^ lam.l3 -
          (x2 ^ (lam.l1 - lam.l2 + 1) * x2 ^ (lam.l2 + 1)) * x1 ^ (lam.l2 + 1) * x0 ^ lam.l3 := by
        ring
    _ = _ := by rw [hexp_mid]

/-- Arithmetic progression sum `∑_{i=0}^n i = n (n + 1) / 2` in `ℚ`. -/
private lemma sum_range_rat (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (i : ℚ)) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- **Universal `GL₃` Weyl Dimension Theorem**:
For **every** three-row partition `λ = (λ₁, λ₂, λ₃)`, evaluating `schurPoly3 λ` at `(1, 1, 1)`
equals both the exact SSYT cardinality `|SSYT3 λ|` and the Weyl dimension formula
`(λ₁ - λ₂ + 1)(λ₁ - λ₃ + 2)(λ₂ - λ₃ + 1) / 2`. -/
theorem schurPoly3_weyl_dimension (lam : Partition3) :
    MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (schurPoly3 lam) =
      (Fintype.card (SSYT3 lam) : ℚ) ∧
    (Fintype.card (SSYT3 lam) : ℚ) =
      ((lam.l1 - lam.l2 + 1 : ℕ) : ℚ) *
      ((lam.l1 - lam.l3 + 2 : ℕ) : ℚ) *
      ((lam.l2 - lam.l3 + 1 : ℕ) : ℚ) / 2 := by
  have heval_card :
      MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (schurPoly3 lam) =
        (Fintype.card (SSYT3 lam) : ℚ) := by
    dsimp [schurPoly3]
    simp [map_sum]
  refine ⟨heval_card, ?_⟩
  rw [Fintype.card_congr (ssyt3EquivGT3 lam)]
  have hcard_sum : (Fintype.card (GT3Pattern lam) : ℚ) =
      ∑ _p : GT3Pattern lam, (1 : ℚ) := by
    simp
  rw [hcard_sum, sum_gt3Pattern_eq_triple_range lam (fun _ _ _ => (1 : ℚ))]
  let a := lam.l1 - lam.l2
  let b := lam.l2 - lam.l3
  have h12 := lam.h12
  have h23 := lam.h23
  have hab : lam.l1 - lam.l3 = a + b := by dsimp [a, b]; omega
  change (∑ i ∈ Finset.range (a + 1),
      ∑ j ∈ Finset.range (b + 1),
        ∑ _k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1), (1 : ℚ)) = _
  have hinner : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
      (∑ _k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1), (1 : ℚ)) =
        (b : ℚ) + 1 + (i : ℚ) - (j : ℚ) := by
    intro i _ j hj
    have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hnat : (lam.l2 + i) - (lam.l3 + j) + 1 + j = b + 1 + i := by
      dsimp [b]; omega
    have hrat : ((((lam.l2 + i) - (lam.l3 + j) + 1 : ℕ) : ℚ)) + (j : ℚ) =
        (b : ℚ) + 1 + (i : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hj_sum : ∀ i ∈ Finset.range (a + 1),
      (∑ j ∈ Finset.range (b + 1),
        ∑ _k ∈ Finset.range ((lam.l2 + i) - (lam.l3 + j) + 1), (1 : ℚ)) =
      ((b : ℚ) + 1) * (((b : ℚ) + 2) / 2 + (i : ℚ)) := by
    intro i hi
    rw [Finset.sum_congr rfl (fun j hj => hinner i hi j hj)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_range_rat]
    push_cast
    ring
  rw [Finset.sum_congr rfl hj_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_rat]
  rw [hab]
  change (((b : ℚ) + 1) * ((((a + 1 : ℕ) : ℚ) * (((b : ℚ) + 2) / 2)) +
      (a : ℚ) * ((a : ℚ) + 1) / 2)) =
    ((a + 1 : ℕ) : ℚ) * ((a + b + 2 : ℕ) : ℚ) * ((b + 1 : ℕ) : ℚ) / 2
  push_cast
  ring

/-! ## 4. Leading Monomial Extraction & Linear Independence of Three-Row Schur Polynomials -/

/-- Vandermonde polynomial `Δ(x₀, x₁, x₂)` is nonzero in `ℚ[x₀, x₁, x₂]`. -/
lemma vandermonde3_ne_zero : vandermonde3 ≠ 0 := by
  intro hzero
  have hev := congr_arg (MvPolynomial.eval ![2, 1, (0 : ℚ)]) hzero
  simp only [vandermonde3, map_mul, map_sub, eval_X, map_zero] at hev
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at hev

/-- Monomial degree vector `(e0, e1, e2) : Fin 3 →₀ ℕ`. -/
def mono3 (e0 e1 e2 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e0, e1, e2]

private lemma mono3_inj_iff {a0 a1 a2 b0 b1 b2 : ℕ} :
    mono3 a0 a1 a2 = mono3 b0 b1 b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  constructor
  · intro h
    have hf := congr_arg Finsupp.equivFunOnFinite h
    simp only [mono3, Equiv.apply_symm_apply] at hf
    exact ⟨congr_fun hf 0, congr_fun hf 1, congr_fun hf 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma X_pow_triple_eq_monomial (a0 a1 a2 : ℕ) :
    (X 0 : MvPolynomial (Fin 3) ℚ) ^ a0 *
      (X 1 : MvPolynomial (Fin 3) ℚ) ^ a1 *
      (X 2 : MvPolynomial (Fin 3) ℚ) ^ a2 =
    MvPolynomial.monomial (mono3 a0 a1 a2) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  refine congr_arg (fun d => MvPolynomial.monomial d (1 : ℚ)) ?_
  ext i
  fin_cases i <;> simp [mono3]

/-- Leading monomial orthogonality of `S₃`-alternants:
for strictly decreasing exponents `e0 > e1 > e2` and `m0 > m1 > m2`, only the identity permutation
can produce a strictly decreasing degree vector, so `[x₀^{e0} x₁^{e1} x₂^{e2}] A_{(m0,m1,m2)}`
equals `1` iff `(m0, m1, m2) = (e0, e1, e2)` and `0` otherwise. -/
lemma coeff_strict_mono3_altPoly3 {e0 e1 e2 m0 m1 m2 : ℕ}
    (he01 : e1 < e0) (he12 : e2 < e1) (hm01 : m1 < m0) (hm12 : m2 < m1) :
    (altPoly3 m0 m1 m2).coeff (mono3 e0 e1 e2) =
      if m0 = e0 ∧ m1 = e1 ∧ m2 = e2 then 1 else 0 := by
  have hexp : altPoly3 m0 m1 m2 =
      MvPolynomial.monomial (mono3 m0 m1 m2) 1 -
      MvPolynomial.monomial (mono3 m0 m2 m1) 1 -
      MvPolynomial.monomial (mono3 m1 m0 m2) 1 +
      MvPolynomial.monomial (mono3 m2 m0 m1) 1 +
      MvPolynomial.monomial (mono3 m1 m2 m0) 1 -
      MvPolynomial.monomial (mono3 m2 m1 m0) 1 := by
    rw [altPoly3_explicit, ← X_pow_triple_eq_monomial, ← X_pow_triple_eq_monomial,
      ← X_pow_triple_eq_monomial, ← X_pow_triple_eq_monomial,
      ← X_pow_triple_eq_monomial, ← X_pow_triple_eq_monomial]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, MvPolynomial.coeff_monomial]
  have hne1 : mono3 m0 m2 m1 ≠ mono3 e0 e1 e2 := by intro h; rw [mono3_inj_iff] at h; omega
  have hne2 : mono3 m1 m0 m2 ≠ mono3 e0 e1 e2 := by intro h; rw [mono3_inj_iff] at h; omega
  have hne3 : mono3 m2 m0 m1 ≠ mono3 e0 e1 e2 := by intro h; rw [mono3_inj_iff] at h; omega
  have hne4 : mono3 m1 m2 m0 ≠ mono3 e0 e1 e2 := by intro h; rw [mono3_inj_iff] at h; omega
  have hne5 : mono3 m2 m1 m0 ≠ mono3 e0 e1 e2 := by intro h; rw [mono3_inj_iff] at h; omega
  simp only [hne1, hne2, hne3, hne4, hne5, ↓reduceIte, sub_zero, add_zero, mono3_inj_iff]

/-- **Universal Linear Independence of Three-Row Schur Polynomials**:
For any injective finite family `f : ι → Partition3` of distinct three-row partitions,
the Schur polynomials `{schurPoly3 (f k)}_{k : ι}` are `ℚ`-linearly independent. -/
theorem schurPoly3_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Partition3) (hf : Function.Injective f)
    (c : ι → ℚ) (hsum : ∑ k : ι, c k • schurPoly3 (f k) = 0) :
    ∀ k : ι, c k = 0 := by
  intro k₀
  have hvsum : vandermonde3 * (∑ k : ι, c k • schurPoly3 (f k)) = 0 := by
    rw [hsum, mul_zero]
  rw [Finset.mul_sum] at hvsum
  have hterm : ∀ k : ι,
      vandermonde3 * (c k • schurPoly3 (f k)) =
        c k • altPoly3 ((f k).l1 + 2) ((f k).l2 + 1) (f k).l3 := fun k => by
    rw [mul_smul_comm, vandermonde3_mul_schurPoly3]
  simp_rw [hterm] at hvsum
  let deg₀ := mono3 ((f k₀).l1 + 2) ((f k₀).l2 + 1) (f k₀).l3
  have hc₀ := congr_arg (fun P : MvPolynomial (Fin 3) ℚ => P.coeff deg₀) hvsum
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc₀
  have hcoeff_each : ∀ k : ι,
      (c k • altPoly3 ((f k).l1 + 2) ((f k).l2 + 1) (f k).l3).coeff deg₀ =
        if k = k₀ then c k else 0 := by
    intro k
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    have he01 : (f k₀).l2 + 1 < (f k₀).l1 + 2 := by have := (f k₀).h12; omega
    have he12 : (f k₀).l3 < (f k₀).l2 + 1 := by have := (f k₀).h23; omega
    have hm01 : (f k).l2 + 1 < (f k).l1 + 2 := by have := (f k).h12; omega
    have hm12 : (f k).l3 < (f k).l2 + 1 := by have := (f k).h23; omega
    rw [coeff_strict_mono3_altPoly3 he01 he12 hm01 hm12]
    by_cases hkk : k = k₀
    · subst hkk; simp
    · have hneq : ¬((f k).l1 + 2 = (f k₀).l1 + 2 ∧
          (f k).l2 + 1 = (f k₀).l2 + 1 ∧ (f k).l3 = (f k₀).l3) := by
        rintro ⟨h1, h2, h3⟩
        apply hkk
        apply hf
        ext <;> omega
      simp only [hneq, hkk, ↓reduceIte, mul_zero]
  simp_rw [hcoeff_each] at hc₀
  simpa using hc₀

/-! ## 5. Complete 7-Sector Decomposition of `(Sym² ℂ³)^{⊗ 3}`, Uniqueness, Positivity, and `216 = 6³` -/

def p600 : Partition3 := ⟨6, 0, 0, by decide, by decide⟩
def p510 : Partition3 := ⟨5, 1, 0, by decide, by decide⟩
def p420 : Partition3 := ⟨4, 2, 0, by decide, by decide⟩
def p411 : Partition3 := ⟨4, 1, 1, by decide, by decide⟩
def p330 : Partition3 := ⟨3, 3, 0, by decide, by decide⟩
def p321 : Partition3 := ⟨3, 2, 1, by decide, by decide⟩
def p222 : Partition3 := ⟨2, 2, 2, by decide, by decide⟩

/-- The seven three-row partitions of `6`:
`[(6,0,0), (5,1,0), (4,2,0), (4,1,1), (3,3,0), (3,2,1), (2,2,2)]`. -/
def gl3SevenPartitions : Fin 7 → Partition3 :=
  ![p600, p510, p420, p411, p330, p321, p222]

/-- The exact Schur-Weyl multiplicities `(1, 2, 3, 1, 1, 2, 1)` of `(Sym² ℂ³)^{⊗ 3}`. -/
def gl3Sym2CubeMult : Fin 7 → ℕ :=
  ![1, 2, 3, 1, 1, 2, 1]

/-- The exact `GL₃` irreducible Weyl dimensions `(28, 35, 27, 10, 10, 8, 1)` of the 7 sectors. -/
def gl3SevenDimensions : Fin 7 → ℕ :=
  ![28, 35, 27, 10, 10, 8, 1]

theorem gl3SevenPartitions_injective : Function.Injective gl3SevenPartitions := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [gl3SevenPartitions, p600, p510, p420, p411, p330, p321, p222] at hij ⊢

theorem gl3SevenPartitions_size_six (k : Fin 7) :
    (gl3SevenPartitions k).size = 6 := by
  fin_cases k <;> rfl

/-- Exhaustive classification: **every** three-row partition `λ` of total size `|λ| = 6`
equals `gl3SevenPartitions k` for a unique index `k ∈ Fin 7`. -/
theorem partition3_size_six_exhaustive (lam : Partition3) (hsize : lam.size = 6) :
    ∃! k : Fin 7, gl3SevenPartitions k = lam := by
  have hex : ∃ k : Fin 7, gl3SevenPartitions k = lam := by
    rcases lam with ⟨l1, l2, l3, h12, h23⟩
    change l1 + l2 + l3 = 6 at hsize
    have hcases :
        (l1 = 6 ∧ l2 = 0 ∧ l3 = 0) ∨
        (l1 = 5 ∧ l2 = 1 ∧ l3 = 0) ∨
        (l1 = 4 ∧ l2 = 2 ∧ l3 = 0) ∨
        (l1 = 4 ∧ l2 = 1 ∧ l3 = 1) ∨
        (l1 = 3 ∧ l2 = 3 ∧ l3 = 0) ∨
        (l1 = 3 ∧ l2 = 2 ∧ l3 = 1) ∨
        (l1 = 2 ∧ l2 = 2 ∧ l3 = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  rcases hex with ⟨k, hk⟩
  exact ⟨k, hk, fun k' hk' => gl3SevenPartitions_injective (hk'.trans hk.symm)⟩

/-- **Main GL₃ Theorem 1 (Exact 7-Sector Character Decomposition Identity)**:
`h₂(x₀, x₁, x₂)³ = 1 s_{(6,0,0)} + 2 s_{(5,1,0)} + 3 s_{(4,2,0)} + 1 s_{(4,1,1)} + 1 s_{(3,3,0)} + 2 s_{(3,2,1)} + 1 s_{(2,2,2)}`. -/
theorem h2Poly3_cube_schur_decomposition :
    h2Poly3 ^ 3 = ∑ k : Fin 7, (gl3Sym2CubeMult k : ℚ) • schurPoly3 (gl3SevenPartitions k) := by
  apply mul_left_cancel₀ vandermonde3_ne_zero
  rw [Finset.mul_sum]
  have hterm : ∀ k : Fin 7,
      vandermonde3 * ((gl3Sym2CubeMult k : ℚ) • schurPoly3 (gl3SevenPartitions k)) =
        (gl3Sym2CubeMult k : ℚ) •
          altPoly3 ((gl3SevenPartitions k).l1 + 2)
            ((gl3SevenPartitions k).l2 + 1) (gl3SevenPartitions k).l3 := fun k => by
    rw [mul_smul_comm, vandermonde3_mul_schurPoly3]
  simp_rw [hterm, Fin.sum_univ_seven]
  change vandermonde3 * h2Poly3 ^ 3 =
    (1 : ℚ) • altPoly3 8 1 0 +
    (2 : ℚ) • altPoly3 7 2 0 +
    (3 : ℚ) • altPoly3 6 3 0 +
    (1 : ℚ) • altPoly3 6 2 1 +
    (1 : ℚ) • altPoly3 5 4 0 +
    (2 : ℚ) • altPoly3 5 3 1 +
    (1 : ℚ) • altPoly3 4 3 2
  simp only [altPoly3_explicit, vandermonde3, h2Poly3, Algebra.smul_def,
    map_one, map_ofNat]
  ring

/-- Explicit expanded 7-term form of the character decomposition of `h₂(x₀, x₁, x₂)³`. -/
theorem h2Poly3_cube_schur_decomposition_explicit :
    h2Poly3 ^ 3 =
      (1 : ℚ) • schurPoly3 p600 +
      (2 : ℚ) • schurPoly3 p510 +
      (3 : ℚ) • schurPoly3 p420 +
      (1 : ℚ) • schurPoly3 p411 +
      (1 : ℚ) • schurPoly3 p330 +
      (2 : ℚ) • schurPoly3 p321 +
      (1 : ℚ) • schurPoly3 p222 := by
  rw [h2Poly3_cube_schur_decomposition, Fin.sum_univ_seven]
  change ((1 : ℕ) : ℚ) • schurPoly3 p600 +
      ((2 : ℕ) : ℚ) • schurPoly3 p510 +
      ((3 : ℕ) : ℚ) • schurPoly3 p420 +
      ((1 : ℕ) : ℚ) • schurPoly3 p411 +
      ((1 : ℕ) : ℚ) • schurPoly3 p330 +
      ((2 : ℕ) : ℚ) • schurPoly3 p321 +
      ((1 : ℕ) : ℚ) • schurPoly3 p222 = _
  push_cast
  rfl

/-- **Main GL₃ Theorem 2a (Linear Independence of the 7 Schur Polynomials)**: -/
theorem gl3SevenSchur_linearIndependent (c : Fin 7 → ℚ)
    (hsum : ∑ k : Fin 7, c k • schurPoly3 (gl3SevenPartitions k) = 0) :
    ∀ k : Fin 7, c k = 0 :=
  schurPoly3_linearIndependent gl3SevenPartitions gl3SevenPartitions_injective c hsum

/-- **Main GL₃ Theorem 2b (Uniqueness of the Schur Multiplicities `(1, 2, 3, 1, 1, 2, 1)`)**:
Any linear expansion `h₂³ = ∑_{k=0}^6 c_k s_{λ^{(k)}}` forces `c_k = gl3Sym2CubeMult k` for all `k`. -/
theorem gl3Sym2CubeMult_unique (c : Fin 7 → ℚ)
    (hdecomp : h2Poly3 ^ 3 = ∑ k : Fin 7, c k • schurPoly3 (gl3SevenPartitions k)) :
    ∀ k : Fin 7, c k = (gl3Sym2CubeMult k : ℚ) := by
  have hdiff : ∑ k : Fin 7,
      (c k - (gl3Sym2CubeMult k : ℚ)) • schurPoly3 (gl3SevenPartitions k) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← hdecomp, ← h2Poly3_cube_schur_decomposition, sub_self]
  intro k
  have hk := gl3SevenSchur_linearIndependent (fun j => c j - (gl3Sym2CubeMult j : ℚ)) hdiff k
  linarith

/-- **Main GL₃ Theorem 2c (Universal Strict Multiplicity Positivity `∀ λ (|λ| = 6), N₃(λ) ≥ 1`)**:
Every three-row partition of `6` appears in `(Sym² ℂ³)^{⊗ 3}` with strictly positive multiplicity
`N₃(λ) ≥ 1` (satisfying the exact threshold assumption of Pillar II). -/
theorem gl3Sym2CubeMult_all_ge_one :
    (∀ k : Fin 7, 1 ≤ gl3Sym2CubeMult k) ∧
    (∀ lam : Partition3, lam.size = 6 →
      ∃! k : Fin 7, gl3SevenPartitions k = lam ∧ 1 ≤ gl3Sym2CubeMult k) := by
  have hpos : ∀ k : Fin 7, 1 ≤ gl3Sym2CubeMult k := by
    intro k
    fin_cases k <;> decide
  refine ⟨hpos, fun lam hsize => ?_⟩
  rcases partition3_size_six_exhaustive lam hsize with ⟨k, hk, huniq⟩
  exact ⟨k, ⟨hk, hpos k⟩, fun k' hk' => huniq k' hk'.1⟩

/-- **Main GL₃ Theorem 3a (Exact Irreducible Weyl Dimensions `28, 35, 27, 10, 10, 8, 1`)**: -/
theorem gl3SevenPartitions_dimensions (k : Fin 7) :
    MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (schurPoly3 (gl3SevenPartitions k)) =
      (gl3SevenDimensions k : ℚ) ∧
    Fintype.card (SSYT3 (gl3SevenPartitions k)) = gl3SevenDimensions k := by
  rcases schurPoly3_weyl_dimension (gl3SevenPartitions k) with ⟨hev, hcard⟩
  have hdim_rat : (Fintype.card (SSYT3 (gl3SevenPartitions k)) : ℚ) =
      (gl3SevenDimensions k : ℚ) := by
    rw [hcard]
    fin_cases k <;>
      (dsimp [gl3SevenPartitions, gl3SevenDimensions, p600, p510, p420, p411, p330, p321, p222];
       norm_num)
  exact ⟨hev.trans hdim_rat, Nat.cast_injective (R := ℚ) hdim_rat⟩

/-- **Main GL₃ Theorem 3b (Complete `216 = 6³` Dimension Conservation)**:
`1·28 + 2·35 + 3·27 + 1·10 + 1·10 + 2·8 + 1·1 = 216 = h₂(1, 1, 1)³ = 6³`. -/
theorem gl3Sym2Cube_dimension_conservation :
    (∑ k : Fin 7, gl3Sym2CubeMult k * gl3SevenDimensions k = 216) ∧
    (1 * 28 + 2 * 35 + 3 * 27 + 1 * 10 + 1 * 10 + 2 * 8 + 1 * 1 = 216) ∧
    (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) h2Poly3 = 6) ∧
    (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (h2Poly3 ^ 3) = 216) ∧
    ((6 : ℕ) ^ 3 = 216) := by
  refine ⟨?_, by norm_num, ?_, ?_, by norm_num⟩
  · simp [Fin.sum_univ_seven, gl3Sym2CubeMult, gl3SevenDimensions]
  · simp [h2Poly3]
    norm_num
  · simp [h2Poly3]
    norm_num

end SchurWeylBlock.ConcreteSchurMultiplicity

end
