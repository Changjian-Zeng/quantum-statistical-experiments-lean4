module

public import QuantumCat.IntertwiningChoi
public import QuantumCat.PureQuantumCatalysis
public import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# Exact Equal-Block Realization of Arbitrary Additive Submonoids & Minimum Catalytic Dimension
(`QuantumCat/SubmonoidRealization.lean` — `additive spectra`)

This module formalizes Pillar II (`additive spectra`): for **any** additive submonoid `S : AddSubmonoid ℕ`
containing at least one positive integer (`∃ a ∈ S, 0 < a`, with **zero extra assumptions**):

1. **Finite Positive Generator Extraction & Mod-`a` Stabilization**:
   Every `S : AddSubmonoid ℕ` containing a positive element equals `AddSubmonoid.closure (G : Set ℕ)`
   for an explicit nonempty finite set `G : Finset ℕ` of positive integers (`a = G.min'`, `b = G.max'`),
   and every residue class of `S` mod `a` has a representative `≤ (a - 1) * b`.
2. **Explicit Rational Faithful Bilateral-Irreducible Experiment Pair `(X_S, Y_S)`**:
   On Hilbert dimension `d = b + 3`, `(submonoidSourceExp G, submonoidTargetExp G)` has purely
   rational entries, strictly positive definite trace-one states (`IsFaithfulExperiment`), trivial
   joint commutants (`IsIrreducibleExperiment`), and common single-copy root fidelity `0 < F < 1`
   (excluding `X_S^{⊗ n} → Y_S^{⊗ m}` whenever `m > n`).
3. **Universal Catalytic Dimension Lower Bound (`minCatDim S n ≤ d_c`)**:
   For every `n ≥ 1` and every finite-dimensional pairwise non-orthogonal (or faithful) quantum
   catalyst `K : Experiment 2 d_c` enabling `(X_S^{⊗ n} ⊗ₑ K) → (Y_S^{⊗ n} ⊗ₑ K)`, spectral
   intertwining and pigeonhole cycle extraction force `minCatDim S n ≤ d_c`.
4. **Commuting Faithful Catalytic Upper Bound & All-`n` Extension**:
   For every `n ≥ 1`, an explicit commuting faithful diagonal catalyst of dimension `minCatDim S n`
   activates `X_S^{⊗ n} → Y_S^{⊗ n}`, and `ExactConvertible (expTensorPow X_S n) (expTensorPow Y_S n) ↔ n ∈ S`.
5. **Exact Unassisted Output Deficit `M(n) = n - 1_{n ∉ S}` via Zero-Calculus Single-Crossing Kernel**:
   An explicit single-crossing doubly-stochastic reduction `geomUniformExp (m + 1) → geomUniformExp m`
   prepares the `n = 1` commuting catalyst of dimension `a` from a single copy of `X_S`, yielding
   `ExactConvertible (expTensorPow X_S n) (expTensorPow Y_S (n - 1))` for every `n ≥ 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCat

open Matrix BigOperators
open scoped ComplexConjugate Classical

/-! ## 1. Arbitrary Positive-Containing `AddSubmonoid ℕ`, Finite Generators & `minCatDim` -/

/-- The minimum positive integer `k ≥ 1` such that `k * n ∈ S` (returns `0` if none exists). -/
def minCatDim (S : AddSubmonoid ℕ) (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 0 < k ∧ k * n ∈ S then Nat.find h else 0

lemma exists_pos_mul_mem_of_pos_mem {S : AddSubmonoid ℕ}
    (hS : ∃ a ∈ S, 0 < a) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k * n ∈ S := by
  rcases hS with ⟨a, ha_mem, ha_pos⟩
  refine ⟨a, ha_pos, ?_⟩
  have hnsmul : n • a ∈ S := nsmul_mem ha_mem n
  rwa [smul_eq_mul, mul_comm] at hnsmul

lemma minCatDim_pos {S : AddSubmonoid ℕ} (hS : ∃ a ∈ S, 0 < a) (n : ℕ) :
    0 < minCatDim S n := by
  have hex := exists_pos_mul_mem_of_pos_mem hS n
  unfold minCatDim
  simp only [hex, ↓reduceDIte]
  exact (Nat.find_spec hex).1

lemma minCatDim_mul_mem {S : AddSubmonoid ℕ} (hS : ∃ a ∈ S, 0 < a) (n : ℕ) :
    minCatDim S n * n ∈ S := by
  have hex := exists_pos_mul_mem_of_pos_mem hS n
  unfold minCatDim
  simp only [hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

lemma minCatDim_le_of_mul_mem {S : AddSubmonoid ℕ} {n k : ℕ}
    (hk : 0 < k) (hmem : k * n ∈ S) :
    minCatDim S n ≤ k := by
  have hex : ∃ m : ℕ, 0 < m ∧ m * n ∈ S := ⟨k, hk, hmem⟩
  unfold minCatDim
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨hk, hmem⟩

lemma minCatDim_eq_one_iff {S : AddSubmonoid ℕ} (hS : ∃ a ∈ S, 0 < a) (n : ℕ) :
    minCatDim S n = 1 ↔ n ∈ S := by
  constructor
  · intro h1
    have hm := minCatDim_mul_mem hS n
    rwa [h1, one_mul] at hm
  · intro hn
    have hle : minCatDim S n ≤ 1 := minCatDim_le_of_mul_mem (by decide) (by rwa [one_mul])
    have hpos : 0 < minCatDim S n := minCatDim_pos hS n
    omega

/-- List-sum characterization of `AddSubmonoid.closure (G : Set ℕ)`. -/
lemma mem_closure_finset_iff_exists_list {G : Finset ℕ} {x : ℕ} :
    x ∈ AddSubmonoid.closure (G : Set ℕ) ↔
      ∃ l : List ℕ, (∀ g ∈ l, g ∈ G) ∧ l.sum = x := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction
      (motive := fun y _ => ∃ l : List ℕ, (∀ g ∈ l, g ∈ G) ∧ l.sum = y)
      (fun g hg => ⟨[g], fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact Finset.mem_coe.mp hg,
        by simp⟩)
      ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
      (fun _ _ _ _ ⟨l₁, h₁, hs₁⟩ ⟨l₂, h₂, hs₂⟩ =>
        ⟨l₁ ++ l₂,
         fun g hg => (List.mem_append.mp hg).elim (h₁ g) (h₂ g),
         by rw [List.sum_append, hs₁, hs₂]⟩)
      hx
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact AddSubmonoid.zero_mem _
    | cons g tl ih =>
      rw [List.sum_cons]
      exact AddSubmonoid.add_mem _
        (AddSubmonoid.subset_closure (Finset.mem_coe.mpr (hl g List.mem_cons_self)))
        (ih fun y hy => hl y (List.mem_cons_of_mem g hy))

/-- **Finite Positive Generator Extraction Theorem**:
    Every additive submonoid `S : AddSubmonoid ℕ` containing a positive integer is generated by
    an explicit nonempty finite set `G : Finset ℕ` of positive integers! -/
theorem exists_pos_finset_generators_of_addSubmonoid (S : AddSubmonoid ℕ)
    (hS : ∃ a ∈ S, 0 < a) :
    ∃ G : Finset ℕ, G.Nonempty ∧ (∀ g ∈ G, 0 < g) ∧
      AddSubmonoid.closure (G : Set ℕ) = S := by
  let a := minCatDim S 1
  have ha_pos : 0 < a := minCatDim_pos hS 1
  have ha_mem : a ∈ S := by simpa [a] using minCatDim_mul_mem hS 1
  let P : Fin a → Prop := fun r => ∃ y : ℕ, 0 < y ∧ y ∈ S ∧ y % a = r.1
  let G : Finset ℕ :=
    insert a ((Finset.univ : Finset (Fin a)).biUnion
      (fun r => if h : P r then {Nat.find h} else ∅))
  have hG_ne : G.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
  have hG_props : ∀ g ∈ G, 0 < g ∧ g ∈ S := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hbi
    · exact ⟨ha_pos, ha_mem⟩
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hbi
      by_cases hp : P r
      · simp only [hp, ↓reduceDIte, Finset.mem_singleton] at hr
        subst hr
        exact ⟨(Nat.find_spec hp).1, (Nat.find_spec hp).2.1⟩
      · simp only [hp, ↓reduceDIte, Finset.notMem_empty] at hr
  refine ⟨G, hG_ne, fun g hg => (hG_props g hg).1, le_antisymm ?_ ?_⟩
  · exact AddSubmonoid.closure_le.mpr fun g hg => (hG_props g (Finset.mem_coe.mp hg)).2
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact AddSubmonoid.zero_mem _
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      let r : Fin a := ⟨x % a, Nat.mod_lt x ha_pos⟩
      have hpr : P r := ⟨x, hx_pos, hx, rfl⟩
      let y₀ := Nat.find hpr
      have hy₀_spec := Nat.find_spec hpr
      have hy₀_le : y₀ ≤ x := Nat.find_min' hpr ⟨hx_pos, hx, rfl⟩
      have hy₀_in_G : y₀ ∈ G := by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
        simp only [hpr, ↓reduceDIte, Finset.mem_singleton]
        dsimp [y₀]
      have hdvd : a ∣ (x - y₀) := by
        have hmod : y₀ % a = x % a := hy₀_spec.2.2
        refine ⟨x / a - y₀ / a, ?_⟩
        have hx_div := Nat.div_add_mod x a
        have hy_div := Nat.div_add_mod y₀ a
        rw [hmod] at hy_div
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases hdvd with ⟨q, hq⟩
      have hx_eq : x = y₀ + q • a := by
        rw [smul_eq_mul, mul_comm]; omega
      rw [hx_eq]
      exact AddSubmonoid.add_mem _
        (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hy₀_in_G))
        (nsmul_mem (AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self a _))) q)

lemma min_generator_eq_minCatDim_one {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    let S := AddSubmonoid.closure (G : Set ℕ)
    minCatDim S 1 = G.min' hG_ne := by
  intro S
  let a := G.min' hG_ne
  have ha_mem_G : a ∈ G := Finset.min'_mem G hG_ne
  have ha_pos : 0 < a := hG_pos a ha_mem_G
  have ha_in_S : a ∈ S := AddSubmonoid.subset_closure (Finset.mem_coe.mpr ha_mem_G)
  have hS_pos : ∃ x ∈ S, 0 < x := ⟨a, ha_in_S, ha_pos⟩
  apply le_antisymm
  · exact minCatDim_le_of_mul_mem ha_pos (by simpa using ha_in_S)
  · have hm_pos : 0 < minCatDim S 1 := minCatDim_pos hS_pos 1
    have hm_mem : minCatDim S 1 ∈ S := by simpa using minCatDim_mul_mem hS_pos 1
    obtain ⟨l, hl_G, hl_sum⟩ := mem_closure_finset_iff_exists_list.mp hm_mem
    cases l with
    | nil => simp at hl_sum; omega
    | cons g tl =>
      have hg_G : g ∈ G := hl_G g List.mem_cons_self
      have ha_le_g : a ≤ g := Finset.min'_le G g hg_G
      rw [List.sum_cons] at hl_sum
      omega

/-- **Mod-`a` Stabilization Lemma (`additive spectra §6`)**:
    For `S = AddSubmonoid.closure ↑G` with `a = G.min'` and `b = G.max'`, every element `x ∈ S`
    has a mod-`a` congruent representative `y ∈ S` with `y ≤ (a - 1) * b`; consequently, above
    `(a - 1) * b`, membership in `S` depends exclusively on the residue modulo `a`! -/
lemma exists_small_mod_rep_in_closure {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {x : ℕ} (hx : x ∈ AddSubmonoid.closure (G : Set ℕ)) :
    let a := G.min' hG_ne
    let b := G.max' hG_ne
    ∃ y ∈ AddSubmonoid.closure (G : Set ℕ), y % a = x % a ∧ y ≤ (a - 1) * b := by
  intro a b
  have ha_pos : 0 < a := hG_pos a (Finset.min'_mem G hG_ne)
  obtain ⟨l₀, hl₀_G, rfl⟩ := mem_closure_finset_iff_exists_list.mp hx
  have hex : ∃ k : ℕ, ∃ l : List ℕ,
      l.length = k ∧ (∀ g ∈ l, g ∈ G) ∧ l.sum % a = l₀.sum % a :=
    ⟨l₀.length, l₀, rfl, hl₀_G, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨l, hl_len, hl_G, hl_mod⟩ := Nat.find_spec hex
  have hk₀_lt : k₀ < a := by
    by_contra hnot
    have ha_le : a ≤ k₀ := not_lt.mp hnot
    let pref : Fin (a + 1) → Fin a := fun i =>
      ⟨(l.take i.1).sum % a, Nat.mod_lt _ ha_pos⟩
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by simp)
    have hord : (i.1 < j.1 ∧ pref i = pref j) ∨ (j.1 < i.1 ∧ pref j = pref i) := by
      have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij_ne
      rcases lt_or_gt_of_ne hne_val with h1 | h2
      · exact Or.inl ⟨h1, hij_eq⟩
      · exact Or.inr ⟨h2, hij_eq.symm⟩
    have hcut : ∀ (u v : ℕ), u < v → v ≤ a →
        (l.take u).sum % a = (l.take v).sum % a → False := by
      intro u v huv hva hmod_uv
      let l' := l.take u ++ l.drop v
      have hl'_len : l'.length < k₀ := by
        dsimp [l']
        rw [List.length_append, List.length_take, List.length_drop, hl_len]
        omega
      have hl'_G : ∀ g ∈ l', g ∈ G := by
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hl_G g (List.mem_of_mem_take h1)
        · exact hl_G g (List.mem_of_mem_drop h2)
      have hl'_mod : l'.sum % a = l₀.sum % a := by
        dsimp [l']
        rw [List.sum_append, Nat.add_mod, hmod_uv, ← Nat.add_mod, List.sum_take_add_sum_drop, hl_mod]
      exact Nat.find_min hex hl'_len ⟨l', rfl, hl'_G, hl'_mod⟩
    rcases hord with ⟨h1, he1⟩ | ⟨h2, he2⟩
    · exact hcut i.1 j.1 h1 (Nat.le_of_lt_succ j.2) (congrArg Fin.val he1)
    · exact hcut j.1 i.1 h2 (Nat.le_of_lt_succ i.2) (congrArg Fin.val he2)
  have hsum_le : ∀ m : List ℕ, (∀ g ∈ m, g ∈ G) → m.sum ≤ m.length * b := by
    intro m hm
    induction m with
    | nil => simp
    | cons g tl ih =>
      rw [List.sum_cons, List.length_cons, Nat.succ_mul, add_comm _ b]
      exact add_le_add (Finset.le_max' G g (hm g List.mem_cons_self))
        (ih fun z hz => hm z (List.mem_cons_of_mem g hz))
  refine ⟨l.sum, mem_closure_finset_iff_exists_list.mpr ⟨l, hl_G, rfl⟩, hl_mod, ?_⟩
  calc
    l.sum ≤ l.length * b := hsum_le l hl_G
    _ = k₀ * b := by rw [hl_len]
    _ ≤ (a - 1) * b := Nat.mul_le_mul_right b (by omega)

lemma mem_closure_of_mod_eq_above {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {x z : ℕ}
    (hx : x ∈ AddSubmonoid.closure (G : Set ℕ))
    (hz_ge : (G.min' hG_ne - 1) * G.max' hG_ne ≤ z)
    (hmod : z % G.min' hG_ne = x % G.min' hG_ne) :
    z ∈ AddSubmonoid.closure (G : Set ℕ) := by
  let a := G.min' hG_ne
  obtain ⟨y, hy_S, hy_mod, hy_le⟩ := exists_small_mod_rep_in_closure hG_ne hG_pos hx
  change y % a = x % a at hy_mod
  change y ≤ (a - 1) * G.max' hG_ne at hy_le
  have hy_le_z : y ≤ z := le_trans hy_le hz_ge
  have hmod_zy : z % a = y % a := hmod.trans hy_mod.symm
  have hdvd : a ∣ (z - y) := by
    refine ⟨z / a - y / a, ?_⟩
    have hz_div := Nat.div_add_mod z a
    have hy_div := Nat.div_add_mod y a
    rw [hmod_zy] at hz_div
    rw [Nat.mul_sub_left_distrib]
    omega
  rcases hdvd with ⟨q, hq⟩
  have hz_eq : z = y + q • a := by
    rw [smul_eq_mul, mul_comm]; omega
  rw [hz_eq]
  have ha_S : a ∈ AddSubmonoid.closure (G : Set ℕ) :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.min'_mem G hG_ne))
  exact AddSubmonoid.add_mem _ hy_S (nsmul_mem ha_S q)

/-! ## 2. Tuple Indexing of `matTensorPow` on `Fin (d ^ n)` -/

/-- Split `(Fin (n + 1) → α) ≃ (Fin n → α) × α` into prefix `Fin.init` and last element `Fin.last n`. -/
def finFunSnocEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (Fin.init f, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := by ext <;> simp

/-- Explicit bijection `(Fin n → Fin d) ≃ Fin (d ^ n)` compatible with `matTensorPow`. -/
def tupleFinEquiv (d : ℕ) : ∀ n : ℕ, (Fin n → Fin d) ≃ Fin (d ^ n)
  | 0 =>
    { toFun := fun _ => 0
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => by ext i; exact Fin.elim0 i
      right_inv := fun u => by fin_cases u; rfl }
  | n + 1 =>
    { toFun := fun x => finProdFinEquiv (tupleFinEquiv d n (Fin.init x), x (Fin.last n))
      invFun := fun p =>
        let q := finProdFinEquiv.symm p
        Fin.snoc ((tupleFinEquiv d n).symm q.1) q.2
      left_inv := fun x => by
        simp only [Equiv.symm_apply_apply, Fin.snoc_init_self]
      right_inv := fun p => by
        change finProdFinEquiv
          (tupleFinEquiv d n
            (Fin.init (Fin.snoc (α := fun _ => Fin d)
              ((tupleFinEquiv d n).symm (finProdFinEquiv.symm p).1)
              (finProdFinEquiv.symm p).2)),
           Fin.snoc (α := fun _ => Fin d)
            ((tupleFinEquiv d n).symm (finProdFinEquiv.symm p).1)
            (finProdFinEquiv.symm p).2 (Fin.last n)) = p
        rw [Fin.init_snoc, Fin.snoc_last, Equiv.apply_symm_apply, Prod.mk.eta]
        exact Equiv.apply_symm_apply finProdFinEquiv p }

lemma matTensorPow_tuple_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (x y : Fin n → Fin d),
      matTensorPow A n (tupleFinEquiv d n x) (tupleFinEquiv d n y) =
        ∏ t : Fin n, A (x t) (y t)
  | 0, x, y => by
      unfold matTensorPow
      have huv : tupleFinEquiv d 0 x = tupleFinEquiv d 0 y := by
        apply Fin.ext
        have h1 := (tupleFinEquiv d 0 x).isLt
        have h2 := (tupleFinEquiv d 0 y).isLt
        change _ < 1 at h1 h2
        omega
      rw [huv, Matrix.one_apply_eq]
      simp
  | n + 1, x, y => by
      change (matTensorPow A n ⊗ₘ A)
        (finProdFinEquiv (tupleFinEquiv d n (Fin.init x), x (Fin.last n)))
        (finProdFinEquiv (tupleFinEquiv d n (Fin.init y), y (Fin.last n))) =
        ∏ t : Fin (n + 1), A (x t) (y t)
      rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        matTensorPow_tuple_apply A n (Fin.init x) (Fin.init y),
        Fin.prod_univ_castSucc]
      rfl

/-- Real `n`-fold matrix tensor power matching `matTensorPow` under `Complex.ofReal`. -/
def matTensorPowReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℝ
  | 0 => 1
  | n + 1 => matTensorReal (matTensorPowReal A n) A

lemma matTensorPowReal_map_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ n : ℕ, (matTensorPowReal A n).map Complex.ofReal =
      matTensorPow (A.map Complex.ofReal) n
  | 0 => by
      unfold matTensorPowReal matTensorPow
      ext i j
      change Complex.ofReal ((1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℝ) i j) =
        (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) i j
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
  | n + 1 => by
      change (matTensorReal (matTensorPowReal A n) A).map Complex.ofReal =
        matTensorPow (A.map Complex.ofReal) n ⊗ₘ A.map Complex.ofReal
      rw [matTensorReal_map_ofReal, matTensorPowReal_map_ofReal A n]

lemma matTensorPowReal_tuple_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (n : ℕ) (x y : Fin n → Fin d),
      matTensorPowReal A n (tupleFinEquiv d n x) (tupleFinEquiv d n y) =
        ∏ t : Fin n, A (x t) (y t)
  | 0, x, y => by
      unfold matTensorPowReal
      have huv : tupleFinEquiv d 0 x = tupleFinEquiv d 0 y := by
        apply Fin.ext
        have h1 := (tupleFinEquiv d 0 x).isLt
        have h2 := (tupleFinEquiv d 0 y).isLt
        change _ < 1 at h1 h2
        omega
      rw [huv, Matrix.one_apply_eq]
      simp
  | n + 1, x, y => by
      change matTensorReal (matTensorPowReal A n) A
        (finProdFinEquiv (tupleFinEquiv d n (Fin.init x), x (Fin.last n)))
        (finProdFinEquiv (tupleFinEquiv d n (Fin.init y), y (Fin.last n))) =
        ∏ t : Fin (n + 1), A (x t) (y t)
      rw [matTensorReal_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        matTensorPowReal_tuple_apply A n (Fin.init x) (Fin.init y),
        Fin.prod_univ_castSucc]
      rfl

lemma matTensorPowReal_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, A i j = A j i) :
    ∀ (n : ℕ) (p q : Fin (d ^ n)), matTensorPowReal A n p q = matTensorPowReal A n q p
  | 0, p, q => by fin_cases p; fin_cases q; rfl
  | n + 1, p, q => matTensorReal_symm (matTensorPowReal_symm hA n) hA p q

lemma matTensorPow_diagonal_real {d : ℕ} (m : Fin d → ℝ) :
    ∀ n : ℕ,
      matTensorPow (diagonal (fun i : Fin d => (m i : ℂ))) n =
        diagonal (fun p : Fin (d ^ n) =>
          ((∏ t : Fin n, m ((tupleFinEquiv d n).symm p t) : ℝ) : ℂ))
  | 0 => by
      ext i j; fin_cases i; fin_cases j; simp [matTensorPow]
  | n + 1 => by
      change matTensorPow (diagonal (fun i : Fin d => (m i : ℂ))) n ⊗ₘ
          diagonal (fun i : Fin d => (m i : ℂ)) = _
      rw [matTensorPow_diagonal_real m n, ← diagonal_matTensor_diagonal_real]
      congr 1
      ext p
      obtain ⟨⟨u, x_last⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨x_init, rfl⟩ := (tupleFinEquiv d n).surjective u
      simp only [Equiv.symm_apply_apply]
      congr 1
      have hsym : (tupleFinEquiv d (n + 1)).symm
          (finProdFinEquiv (tupleFinEquiv d n x_init, x_last)) =
          Fin.snoc (α := fun _ => Fin d) x_init x_last := by
        change Fin.snoc (α := fun _ => Fin d)
          ((tupleFinEquiv d n).symm (finProdFinEquiv.symm (finProdFinEquiv (tupleFinEquiv d n x_init, x_last))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (tupleFinEquiv d n x_init, x_last))).2 = _
        simp only [Equiv.symm_apply_apply]
      rw [hsym, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma matTensorPow_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, matTensorPow A n * matTensorPow B n = matTensorPow (A * B) n
  | 0 => by
      unfold matTensorPow
      exact Matrix.mul_one 1
  | n + 1 => by
      change (matTensorPow A n ⊗ₘ A) * (matTensorPow B n ⊗ₘ B) =
        matTensorPow (A * B) n ⊗ₘ (A * B)
      rw [matTensor_mul, matTensorPow_mul A B n]

/-! ## 3. Explicit Rational Faithful Bilateral-Irreducible Pair `(submonoidSourceExp, submonoidTargetExp)` -/

/-- Geometric sum `S_l = ∑_{j=0}^{l-1} 4⁻ʲ`. -/
def geomFourSum (l : ℕ) : ℝ :=
  ∑ j : Fin l, (4 : ℝ)⁻¹ ^ (j : ℕ)

lemma geomFourSum_pos {l : ℕ} (hl : 0 < l) : 0 < geomFourSum l := by
  unfold geomFourSum
  refine Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, hl⟩, Finset.mem_univ _⟩

/-- Dimension `d = b + 3` for generator set `G`. -/
def submonoidDim {G : Finset ℕ} (hG_ne : G.Nonempty) : ℕ :=
  G.max' hG_ne + 3

lemma submonoidDim_ge_four {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    4 ≤ submonoidDim hG_ne := by
  unfold submonoidDim
  have hpos : 0 < G.max' hG_ne := hG_pos _ (Finset.max'_mem G hG_ne)
  omega

/-- Finite coherence window `N = a * b + a`. -/
def submonoidWindow {G : Finset ℕ} (hG_ne : G.Nonempty) : ℕ :=
  G.min' hG_ne * G.max' hG_ne + G.min' hG_ne

/-- Source coherence weight `ε = 1 / (8 d)`. -/
def submonoidEps {G : Finset ℕ} (hG_ne : G.Nonempty) : ℝ :=
  1 / (8 * (submonoidDim hG_ne : ℝ))

/-- Target coherence weight `δ = ε^N / (2 (a d^N)²)`. -/
def submonoidDelta {G : Finset ℕ} (hG_ne : G.Nonempty) : ℝ :=
  let a := G.min' hG_ne
  let d := submonoidDim hG_ne
  let N := submonoidWindow hG_ne
  submonoidEps hG_ne ^ N / (2 * ((a : ℝ) * (d : ℝ) ^ N) ^ 2)

/-- Source off-diagonal edge predicate: all adjacent edges `x ↔ x + 1` plus long edges
    `x ↔ x + 2` for `x ∈ insert 0 G`. -/
def isSubmonoidXOffEdge (G : Finset ℕ) {d : ℕ} (i j : Fin d) : Bool :=
  ((i : ℕ) + 1 == (j : ℕ)) || ((j : ℕ) + 1 == (i : ℕ)) ||
  (((i : ℕ) + 2 == (j : ℕ)) && decide ((i : ℕ) ∈ insert 0 G)) ||
  (((j : ℕ) + 2 == (i : ℕ)) && decide ((j : ℕ) ∈ insert 0 G))

/-- Target off-diagonal edge predicate: all adjacent edges `x ↔ x + 1` plus `1 ↔ 3`. -/
def isSubmonoidYOffEdge {d : ℕ} (i j : Fin d) : Bool :=
  ((i : ℕ) + 1 == (j : ℕ)) || ((j : ℕ) + 1 == (i : ℕ)) ||
  ((i : ℕ) == 1 && (j : ℕ) == 3) || ((i : ℕ) == 3 && (j : ℕ) == 1)

/-- Real row-1 matrix `B_X` of `submonoidSourceExp`. -/
def submonoidBXReal {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℝ :=
  let d := submonoidDim hG_ne
  Matrix.of fun i j =>
    if i = j then 1 / (d : ℝ)
    else if isSubmonoidXOffEdge G i j then submonoidEps hG_ne
    else 0

/-- Real row-1 matrix `B_Y` of `submonoidTargetExp`. -/
def submonoidBYReal {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℝ :=
  let d := submonoidDim hG_ne
  Matrix.of fun i j =>
    if i = j then 1 / (d : ℝ)
    else if isSubmonoidYOffEdge i j then submonoidDelta hG_ne
    else 0

/-- Normalization constant `c² = d / S_d`. -/
def submonoidCSq {G : Finset ℕ} (hG_ne : G.Nonempty) : ℝ :=
  (submonoidDim hG_ne : ℝ) / geomFourSum (submonoidDim hG_ne)

/-- Diagonal profile `m_x = √(c²) · 2⁻ˣ` for `M_op`. -/
def submonoidMVec {G : Finset ℕ} (hG_ne : G.Nonempty) (x : Fin (submonoidDim hG_ne)) : ℝ :=
  Real.sqrt (submonoidCSq hG_ne) / (2 : ℝ) ^ (x : ℕ)

/-- Diagonal geometric-mean operator `M_op = diag(submonoidMVec)`. -/
def submonoidMOp {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℂ :=
  diagonal (fun x => (submonoidMVec hG_ne x : ℂ))

/-- Inverse diagonal operator `M_op⁻¹`. -/
def submonoidMOpInv {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℂ :=
  diagonal (fun x => (((submonoidMVec hG_ne x)⁻¹ : ℝ) : ℂ))

/-- Real row-0 matrix `A_X = M_op B_X M_op` (purely rational entries!). -/
def submonoidAXReal {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℝ :=
  Matrix.of fun i j =>
    (submonoidCSq hG_ne / (2 : ℝ) ^ ((i : ℕ) + (j : ℕ))) * submonoidBXReal hG_ne i j

/-- Real row-0 matrix `A_Y = M_op B_Y M_op` (purely rational entries!). -/
def submonoidAYReal {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℝ :=
  Matrix.of fun i j =>
    (submonoidCSq hG_ne / (2 : ℝ) ^ ((i : ℕ) + (j : ℕ))) * submonoidBYReal hG_ne i j

/-- Explicit rational binary source experiment `X_S` of `additive spectra`. -/
def submonoidSourceExp {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Experiment 2 (submonoidDim hG_ne) :=
  ![(submonoidAXReal hG_ne).map Complex.ofReal, (submonoidBXReal hG_ne).map Complex.ofReal]

/-- Explicit rational binary target experiment `Y_S` of `additive spectra`. -/
def submonoidTargetExp {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Experiment 2 (submonoidDim hG_ne) :=
  ![(submonoidAYReal hG_ne).map Complex.ofReal, (submonoidBYReal hG_ne).map Complex.ofReal]

/-! ### Structural Lemmas for `(submonoidSourceExp, submonoidTargetExp)` -/

lemma submonoidCSq_pos {G : Finset ℕ} (hG_ne : G.Nonempty) :
    0 < submonoidCSq hG_ne := by
  unfold submonoidCSq
  have hd : 0 < submonoidDim hG_ne := by unfold submonoidDim; omega
  exact div_pos (Nat.cast_pos.mpr hd) (geomFourSum_pos hd)

lemma submonoidMVec_pos {G : Finset ℕ} (hG_ne : G.Nonempty)
    (x : Fin (submonoidDim hG_ne)) :
    0 < submonoidMVec hG_ne x := by
  unfold submonoidMVec
  exact div_pos (Real.sqrt_pos.mpr (submonoidCSq_pos hG_ne)) (by positivity)

lemma submonoidMVec_injective {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Function.Injective (submonoidMVec hG_ne) := by
  intro x y hxy
  unfold submonoidMVec at hxy
  have hc : 0 < Real.sqrt (submonoidCSq hG_ne) := Real.sqrt_pos.mpr (submonoidCSq_pos hG_ne)
  have hx_pos : (0 : ℝ) < (2 : ℝ) ^ (x : ℕ) := by positivity
  have hy_pos : (0 : ℝ) < (2 : ℝ) ^ (y : ℕ) := by positivity
  have h1 : Real.sqrt (submonoidCSq hG_ne) * (2 : ℝ) ^ (y : ℕ) =
      Real.sqrt (submonoidCSq hG_ne) * (2 : ℝ) ^ (x : ℕ) :=
    (div_eq_div_iff (ne_of_gt hx_pos) (ne_of_gt hy_pos)).mp hxy
  have hpow : (2 : ℝ) ^ (x : ℕ) = (2 : ℝ) ^ (y : ℕ) :=
    (mul_left_cancel₀ (ne_of_gt hc) h1).symm
  have hpow_nat : (2 : ℕ) ^ (x : ℕ) = (2 : ℕ) ^ (y : ℕ) := by exact_mod_cast hpow
  exact Fin.ext (Nat.pow_right_injective (by decide) hpow_nat)

lemma submonoidMVec_mul {G : Finset ℕ} (hG_ne : G.Nonempty)
    (x y : Fin (submonoidDim hG_ne)) :
    submonoidMVec hG_ne x * submonoidMVec hG_ne y =
      submonoidCSq hG_ne / (2 : ℝ) ^ ((x : ℕ) + (y : ℕ)) := by
  unfold submonoidMVec
  have hsq : Real.sqrt (submonoidCSq hG_ne) * Real.sqrt (submonoidCSq hG_ne) = submonoidCSq hG_ne :=
    Real.mul_self_sqrt (le_of_lt (submonoidCSq_pos hG_ne))
  rw [div_mul_div_comm, hsq, pow_add]

lemma submonoidEps_pos {G : Finset ℕ} (hG_ne : G.Nonempty) :
    0 < submonoidEps hG_ne := by
  unfold submonoidEps
  have hd : 0 < submonoidDim hG_ne := by unfold submonoidDim; omega
  positivity

lemma submonoidDelta_pos {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    0 < submonoidDelta hG_ne := by
  unfold submonoidDelta
  have ha : 0 < G.min' hG_ne := hG_pos _ (Finset.min'_mem G hG_ne)
  have hd : 0 < submonoidDim hG_ne := by unfold submonoidDim; omega
  have heps : 0 < submonoidEps hG_ne := submonoidEps_pos hG_ne
  positivity

lemma submonoidDelta_lt_eps {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    submonoidDelta hG_ne < submonoidEps hG_ne := by
  unfold submonoidDelta
  have ha : 1 ≤ G.min' hG_ne := hG_pos _ (Finset.min'_mem G hG_ne)
  have hb : 1 ≤ G.max' hG_ne := hG_pos _ (Finset.max'_mem G hG_ne)
  have hd : 4 ≤ submonoidDim hG_ne := submonoidDim_ge_four hG_ne hG_pos
  have hN_pos : 1 ≤ submonoidWindow hG_ne := by unfold submonoidWindow; nlinarith
  have heps_pos : 0 < submonoidEps hG_ne := submonoidEps_pos hG_ne
  have heps_le : submonoidEps hG_ne ≤ 1 := by
    unfold submonoidEps
    have hdR : (1 : ℝ) ≤ 8 * (submonoidDim hG_ne : ℝ) := by
      have : (4 : ℝ) ≤ (submonoidDim hG_ne : ℝ) := Nat.ofNat_le_cast.mpr hd
      linarith
    exact div_le_one_of_le₀ hdR (by positivity)
  have hpow_le : submonoidEps hG_ne ^ submonoidWindow hG_ne ≤ submonoidEps hG_ne := by
    calc
      submonoidEps hG_ne ^ submonoidWindow hG_ne
          ≤ submonoidEps hG_ne ^ 1 :=
            pow_le_pow_of_le_one (le_of_lt heps_pos) heps_le hN_pos
      _ = submonoidEps hG_ne := pow_one _
  have hden_gt : (1 : ℝ) < 2 * ((G.min' hG_ne : ℝ) * (submonoidDim hG_ne : ℝ) ^ submonoidWindow hG_ne) ^ 2 := by
    have haR : (1 : ℝ) ≤ (G.min' hG_ne : ℝ) := Nat.one_le_cast.mpr ha
    have hdR : (1 : ℝ) ≤ (submonoidDim hG_ne : ℝ) := by
      have : 1 ≤ submonoidDim hG_ne := by omega
      exact Nat.one_le_cast.mpr this
    have hpow1 : (1 : ℝ) ≤ (submonoidDim hG_ne : ℝ) ^ submonoidWindow hG_ne := one_le_pow₀ hdR
    have hprod : (1 : ℝ) ≤ (G.min' hG_ne : ℝ) * (submonoidDim hG_ne : ℝ) ^ submonoidWindow hG_ne :=
      one_le_mul_of_one_le_of_one_le haR hpow1
    nlinarith
  calc
    submonoidEps hG_ne ^ submonoidWindow hG_ne /
        (2 * ((G.min' hG_ne : ℝ) * (submonoidDim hG_ne : ℝ) ^ submonoidWindow hG_ne) ^ 2)
        < submonoidEps hG_ne ^ submonoidWindow hG_ne / 1 :=
          div_lt_div_of_pos_left (pow_pos heps_pos _) zero_lt_one hden_gt
    _ ≤ submonoidEps hG_ne := by rw [div_one]; exact hpow_le

lemma isSubmonoidXOffEdge_symm (G : Finset ℕ) {d : ℕ} (i j : Fin d) :
    isSubmonoidXOffEdge G i j = isSubmonoidXOffEdge G j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isSubmonoidXOffEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

lemma submonoidBXReal_symm {G : Finset ℕ} (hG_ne : G.Nonempty)
    (i j : Fin (submonoidDim hG_ne)) :
    submonoidBXReal hG_ne i j = submonoidBXReal hG_ne j i := by
  unfold submonoidBXReal
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    rw [isSubmonoidXOffEdge_symm G i j]
    simp [hij, hji]

lemma submonoidBYReal_symm {G : Finset ℕ} (hG_ne : G.Nonempty)
    (i j : Fin (submonoidDim hG_ne)) :
    submonoidBYReal hG_ne i j = submonoidBYReal hG_ne j i := by
  unfold submonoidBYReal
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    have he : isSubmonoidYOffEdge i j = isSubmonoidYOffEdge j i := by
      apply Bool.eq_iff_iff.mpr
      simp only [isSubmonoidYOffEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      omega
    rw [he]
    simp [hij, hji]

lemma submonoidSourceExp_row0_eq_conj {G : Finset ℕ} (hG_ne : G.Nonempty) :
    submonoidSourceExp hG_ne 0 =
      submonoidMOp hG_ne * submonoidSourceExp hG_ne 1 * submonoidMOp hG_ne := by
  unfold submonoidSourceExp submonoidMOp
  ext i j
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_diagonal, diagonal_mul,
    Matrix.map_apply, submonoidAXReal, Matrix.of_apply]
  rw [← submonoidMVec_mul hG_ne i j]
  push_cast
  ring

lemma submonoidTargetExp_row0_eq_conj {G : Finset ℕ} (hG_ne : G.Nonempty) :
    submonoidTargetExp hG_ne 0 =
      submonoidMOp hG_ne * submonoidTargetExp hG_ne 1 * submonoidMOp hG_ne := by
  unfold submonoidTargetExp submonoidMOp
  ext i j
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_diagonal, diagonal_mul,
    Matrix.map_apply, submonoidAYReal, Matrix.of_apply]
  rw [← submonoidMVec_mul hG_ne i j]
  push_cast
  ring

lemma submonoidMOp_mul_inv {G : Finset ℕ} (hG_ne : G.Nonempty) :
    submonoidMOp hG_ne * submonoidMOpInv hG_ne = 1 ∧
    submonoidMOpInv hG_ne * submonoidMOp hG_ne = 1 := by
  constructor <;> (
    unfold submonoidMOp submonoidMOpInv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hne : (submonoidMVec hG_ne i : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (submonoidMVec_pos hG_ne i))
      push_cast
      simp [mul_inv_cancel₀ hne, inv_mul_cancel₀ hne]
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h])

/-- Every entry of `submonoidSourceExp` and `submonoidTargetExp` is an exact rational number! -/
theorem submonoid_experiments_entries_rational {G : Finset ℕ} (hG_ne : G.Nonempty)
    (l : Fin 2) (i j : Fin (submonoidDim hG_ne)) :
    (∃ q : ℚ, submonoidSourceExp hG_ne l i j = (q : ℂ)) ∧
    (∃ q : ℚ, submonoidTargetExp hG_ne l i j = (q : ℂ)) := by
  let d := submonoidDim hG_ne
  let a := G.min' hG_ne
  let N := submonoidWindow hG_ne
  let S_q : ℚ := ∑ x : Fin d, (4 : ℚ)⁻¹ ^ (x : ℕ)
  let c_q : ℚ := (d : ℚ) / S_q
  let eps_q : ℚ := 1 / (8 * (d : ℚ))
  let delta_q : ℚ := eps_q ^ N / (2 * ((a : ℚ) * (d : ℚ) ^ N) ^ 2)
  have hS : (S_q : ℝ) = geomFourSum d := by
    dsimp [S_q, geomFourSum]; push_cast; rfl
  have hc : (c_q : ℝ) = submonoidCSq hG_ne := by
    dsimp [c_q, submonoidCSq, d]; rw [← hS]; push_cast; rfl
  have heps : (eps_q : ℝ) = submonoidEps hG_ne := by
    dsimp [eps_q, submonoidEps, d]; push_cast; rfl
  have hdelta : (delta_q : ℝ) = submonoidDelta hG_ne := by
    dsimp [delta_q, submonoidDelta, a, d, N]; rw [← heps]; push_cast; rfl
  let bx_q : ℚ := if i = j then 1 / (d : ℚ) else if isSubmonoidXOffEdge G i j then eps_q else 0
  let by_q : ℚ := if i = j then 1 / (d : ℚ) else if isSubmonoidYOffEdge i j then delta_q else 0
  have hbx : (bx_q : ℝ) = submonoidBXReal hG_ne i j := by
    dsimp [bx_q, submonoidBXReal, d]
    split_ifs <;> push_cast [heps] <;> rfl
  have hby : (by_q : ℝ) = submonoidBYReal hG_ne i j := by
    dsimp [by_q, submonoidBYReal, d]
    split_ifs <;> push_cast [hdelta] <;> rfl
  constructor
  · fin_cases l
    · refine ⟨(c_q / (2 : ℚ) ^ ((i : ℕ) + (j : ℕ))) * bx_q, ?_⟩
      change ((submonoidAXReal hG_ne i j : ℝ) : ℂ) = _
      unfold submonoidAXReal
      simp only [Matrix.of_apply, ← hc, ← hbx]
      push_cast; rfl
    · refine ⟨bx_q, ?_⟩
      change ((submonoidBXReal hG_ne i j : ℝ) : ℂ) = _
      rw [← hbx]; norm_cast
  · fin_cases l
    · refine ⟨(c_q / (2 : ℚ) ^ ((i : ℕ) + (j : ℕ))) * by_q, ?_⟩
      change ((submonoidAYReal hG_ne i j : ℝ) : ℂ) = _
      unfold submonoidAYReal
      simp only [Matrix.of_apply, ← hc, ← hby]
      push_cast; rfl
    · refine ⟨by_q, ?_⟩
      change ((submonoidBYReal hG_ne i j : ℝ) : ℂ) = _
      rw [← hby]; norm_cast

/-- Row off-diagonal degree bound: for any `i : Fin d`, at most `4` indices `j ≠ i` satisfy
    `|j - i| ∈ {1, 2}`! -/
lemma card_filter_dist_le_two_le_four {d : ℕ} (i : Fin d) :
    ((Finset.univ.erase i).filter (fun j : Fin d =>
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
      (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ))).card ≤ 4 := by
  let S := (Finset.univ.erase i).filter (fun j : Fin d =>
    (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
    (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ))
  let tag : Fin d → Fin 4 := fun j =>
    if (i : ℕ) + 1 = (j : ℕ) then 0
    else if (j : ℕ) + 1 = (i : ℕ) then 1
    else if (i : ℕ) + 2 = (j : ℕ) then 2
    else 3
  have hinj : Set.InjOn tag (S : Set (Fin d)) := by
    intro j₁ hj₁ j₂ hj₂ htag
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    dsimp [tag] at htag
    apply Fin.ext
    split_ifs at htag <;> omega
  calc
    S.card ≤ (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _) hinj
    _ = 4 := by simp

/-- `submonoidSourceExp` is a faithful (strictly positive definite, trace-one) experiment. -/
theorem isFaithful_submonoidSourceExp {G : Finset ℕ} (hG_ne : G.Nonempty) :
    IsFaithfulExperiment (submonoidSourceExp hG_ne) := by
  let d := submonoidDim hG_ne
  have hd_pos : 0 < d := by dsimp [d, submonoidDim]; omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have heps_pos : 0 < submonoidEps hG_ne := submonoidEps_pos hG_ne
  have hB_pd : IsPD (submonoidSourceExp hG_ne 1) := by
    change IsPD ((submonoidBXReal hG_ne).map Complex.ofReal)
    refine isPD_of_strict_diag_dominant_real (submonoidBXReal_symm hG_ne) fun i => ?_
    let Nbr := (Finset.univ.erase i).filter (fun j : Fin (submonoidDim hG_ne) =>
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
      (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ))
    have hterm_le : ∀ j ∈ Finset.univ.erase i,
        |submonoidBXReal hG_ne i j| ≤ if j ∈ Nbr then submonoidEps hG_ne else 0 := by
      intro j hj
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      unfold submonoidBXReal
      simp only [Matrix.of_apply, hne, ↓reduceIte]
      by_cases hedge : isSubmonoidXOffEdge G i j = true
      · have hm : j ∈ Nbr := by
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          simp only [isSubmonoidXOffEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hedge
          omega
        simp [hedge, hm, abs_of_pos heps_pos]
      · simp only [Bool.not_eq_true] at hedge
        simp only [hedge, Bool.false_eq_true, ↓reduceIte, abs_zero]
        split_ifs
        · exact le_of_lt heps_pos
        · exact le_refl 0
    have hsum_le : (∑ j ∈ Finset.univ.erase i, |submonoidBXReal hG_ne i j|) ≤
        4 * submonoidEps hG_ne := by
      calc
        (∑ j ∈ Finset.univ.erase i, |submonoidBXReal hG_ne i j|)
            ≤ ∑ j ∈ Finset.univ.erase i, (if j ∈ Nbr then submonoidEps hG_ne else 0) :=
              Finset.sum_le_sum hterm_le
        _ = (Nbr.card : ℝ) * submonoidEps hG_ne := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * submonoidEps hG_ne := by
              have hc : (Nbr.card : ℝ) ≤ 4 := by
                exact_mod_cast card_filter_dist_le_two_le_four (d := submonoidDim hG_ne) i
              exact mul_le_mul_of_nonneg_right hc (le_of_lt heps_pos)
    have hdiag_eq : submonoidBXReal hG_ne i i = 1 / (d : ℝ) := by
      simp [submonoidBXReal, d]
    rw [hdiag_eq]
    have h4eps : 4 * submonoidEps hG_ne < 1 / (d : ℝ) := by
      unfold submonoidEps
      change 4 * (1 / (8 * (d : ℝ))) < 1 / (d : ℝ)
      field_simp [ne_of_gt hdR_pos]
      norm_num
    linarith
  intro l
  fin_cases l
  · change IsFaithfulState (submonoidSourceExp hG_ne 0)
    refine ⟨?_, ?_⟩
    · rw [submonoidSourceExp_row0_eq_conj hG_ne]
      exact isPD_conj_pos_diag hB_pd (submonoidMVec_pos hG_ne)
    · change Matrix.trace ((submonoidAXReal hG_ne).map Complex.ofReal) = 1
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, submonoidAXReal,
        submonoidBXReal, Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_sum]
      norm_cast
      push_cast
      have hterm : ∀ i : Fin (submonoidDim hG_ne),
          (submonoidCSq hG_ne / (2 : ℝ) ^ ((i : ℕ) + (i : ℕ))) * (1 / (submonoidDim hG_ne : ℝ)) =
          (4 : ℝ)⁻¹ ^ (i : ℕ) / geomFourSum (submonoidDim hG_ne) := by
        intro i
        unfold submonoidCSq
        have h24 : (2 : ℝ) ^ ((i : ℕ) + (i : ℕ)) = (4 : ℝ) ^ (i : ℕ) := by
          rw [← two_mul, pow_mul]; norm_num
        rw [h24, inv_pow]
        have hdR' : (0 : ℝ) < (submonoidDim hG_ne : ℝ) := hdR_pos
        have hS' : (0 : ℝ) < geomFourSum (submonoidDim hG_ne) := geomFourSum_pos hd_pos
        field_simp [ne_of_gt hdR', ne_of_gt hS']
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div]
      exact div_self (ne_of_gt (geomFourSum_pos hd_pos))
  · change IsFaithfulState (submonoidSourceExp hG_ne 1)
    refine ⟨hB_pd, ?_⟩
    change Matrix.trace ((submonoidBXReal hG_ne).map Complex.ofReal) = 1
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, submonoidBXReal,
      Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_sum]
    norm_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt (by dsimp [d] at hdR_pos; exact hdR_pos))

/-- `submonoidTargetExp` is a faithful (strictly positive definite, trace-one) experiment. -/
theorem isFaithful_submonoidTargetExp {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    IsFaithfulExperiment (submonoidTargetExp hG_ne) := by
  let d := submonoidDim hG_ne
  have hd_pos : 0 < d := by dsimp [d, submonoidDim]; omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdel_pos : 0 < submonoidDelta hG_ne := submonoidDelta_pos hG_ne hG_pos
  have hdel_lt_eps : submonoidDelta hG_ne < submonoidEps hG_ne := submonoidDelta_lt_eps hG_ne hG_pos
  have hB_pd : IsPD (submonoidTargetExp hG_ne 1) := by
    change IsPD ((submonoidBYReal hG_ne).map Complex.ofReal)
    refine isPD_of_strict_diag_dominant_real (submonoidBYReal_symm hG_ne) fun i => ?_
    let Nbr := (Finset.univ.erase i).filter (fun j : Fin (submonoidDim hG_ne) =>
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
      (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ))
    have hterm_le : ∀ j ∈ Finset.univ.erase i,
        |submonoidBYReal hG_ne i j| ≤ if j ∈ Nbr then submonoidDelta hG_ne else 0 := by
      intro j hj
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      unfold submonoidBYReal
      simp only [Matrix.of_apply, hne, ↓reduceIte]
      by_cases hedge : isSubmonoidYOffEdge i j = true
      · have hm : j ∈ Nbr := by
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          simp only [isSubmonoidYOffEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hedge
          omega
        simp [hedge, hm, abs_of_pos hdel_pos]
      · simp only [Bool.not_eq_true] at hedge
        simp only [hedge, Bool.false_eq_true, ↓reduceIte, abs_zero]
        split_ifs
        · exact le_of_lt hdel_pos
        · exact le_refl 0
    have hsum_le : (∑ j ∈ Finset.univ.erase i, |submonoidBYReal hG_ne i j|) ≤
        4 * submonoidDelta hG_ne := by
      calc
        (∑ j ∈ Finset.univ.erase i, |submonoidBYReal hG_ne i j|)
            ≤ ∑ j ∈ Finset.univ.erase i, (if j ∈ Nbr then submonoidDelta hG_ne else 0) :=
              Finset.sum_le_sum hterm_le
        _ = (Nbr.card : ℝ) * submonoidDelta hG_ne := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * submonoidDelta hG_ne := by
              have hc : (Nbr.card : ℝ) ≤ 4 := by
                exact_mod_cast card_filter_dist_le_two_le_four (d := submonoidDim hG_ne) i
              exact mul_le_mul_of_nonneg_right hc (le_of_lt hdel_pos)
    have hdiag_eq : submonoidBYReal hG_ne i i = 1 / (d : ℝ) := by
      simp [submonoidBYReal, d]
    rw [hdiag_eq]
    have h4eps : 4 * submonoidEps hG_ne < 1 / (d : ℝ) := by
      unfold submonoidEps
      change 4 * (1 / (8 * (d : ℝ))) < 1 / (d : ℝ)
      field_simp [ne_of_gt hdR_pos]
      norm_num
    linarith
  intro l
  fin_cases l
  · change IsFaithfulState (submonoidTargetExp hG_ne 0)
    refine ⟨?_, ?_⟩
    · rw [submonoidTargetExp_row0_eq_conj hG_ne]
      exact isPD_conj_pos_diag hB_pd (submonoidMVec_pos hG_ne)
    · change Matrix.trace ((submonoidAYReal hG_ne).map Complex.ofReal) = 1
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, submonoidAYReal,
        submonoidBYReal, Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_sum]
      norm_cast
      push_cast
      have hterm : ∀ i : Fin (submonoidDim hG_ne),
          (submonoidCSq hG_ne / (2 : ℝ) ^ ((i : ℕ) + (i : ℕ))) * (1 / (submonoidDim hG_ne : ℝ)) =
          (4 : ℝ)⁻¹ ^ (i : ℕ) / geomFourSum (submonoidDim hG_ne) := by
        intro i
        unfold submonoidCSq
        have h24 : (2 : ℝ) ^ ((i : ℕ) + (i : ℕ)) = (4 : ℝ) ^ (i : ℕ) := by
          rw [← two_mul, pow_mul]; norm_num
        rw [h24, inv_pow]
        have hdR' : (0 : ℝ) < (submonoidDim hG_ne : ℝ) := hdR_pos
        have hS' : (0 : ℝ) < geomFourSum (submonoidDim hG_ne) := geomFourSum_pos hd_pos
        field_simp [ne_of_gt hdR', ne_of_gt hS']
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div]
      exact div_self (ne_of_gt (geomFourSum_pos hd_pos))
  · change IsFaithfulState (submonoidTargetExp hG_ne 1)
    refine ⟨hB_pd, ?_⟩
    change Matrix.trace ((submonoidBYReal hG_ne).map Complex.ofReal) = 1
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, submonoidBYReal,
      Matrix.of_apply, ↓reduceIte, ← Complex.ofReal_sum]
    norm_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt (by dsimp [d] at hdR_pos; exact hdR_pos))

/-- Both `submonoidSourceExp` and `submonoidTargetExp` are irreducible (joint commutant `= ℂ · 1`)! -/
theorem isIrreducible_submonoidExperiments {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    IsIrreducibleExperiment (submonoidSourceExp hG_ne) ∧
    IsIrreducibleExperiment (submonoidTargetExp hG_ne) := by
  let d := submonoidDim hG_ne
  have hd_pos : 0 < d := by dsimp [d, submonoidDim]; omega
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hpath : ∀ {B : Matrix (Fin d) (Fin d) ℂ},
      (∀ k : ℕ, (hk : k + 1 < d) → B ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0) →
      ∀ i : Fin d, Relation.ReflTransGen (fun u v => B u v ≠ 0) i₀ i := by
    intro B hadj ⟨n, hn⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact Relation.ReflTransGen.tail (ih (by omega)) (hadj k hn)
  constructor
  · have heq : submonoidSourceExp hG_ne =
        ![submonoidMOp hG_ne * submonoidSourceExp hG_ne 1 * submonoidMOp hG_ne,
          submonoidSourceExp hG_ne 1] := by
      ext l i j
      fin_cases l
      · change (submonoidSourceExp hG_ne 0) i j =
          (submonoidMOp hG_ne * submonoidSourceExp hG_ne 1 * submonoidMOp hG_ne) i j
        rw [submonoidSourceExp_row0_eq_conj hG_ne]
      · rfl
    rw [heq]
    refine isIrreducible_of_simple_diag_and_connected
      (submonoidMVec_pos hG_ne) (submonoidMVec_injective hG_ne)
      (isFaithful_submonoidSourceExp hG_ne 1).1 i₀ (hpath fun k hk => ?_)
    change ((submonoidBXReal hG_ne ⟨k, _⟩ ⟨k + 1, hk⟩ : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    unfold submonoidBXReal
    have hne : (⟨k, by omega⟩ : Fin d) ≠ ⟨k + 1, hk⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hedge : isSubmonoidXOffEdge G (⟨k, by omega⟩ : Fin d) ⟨k + 1, hk⟩ = true := by
      simp [isSubmonoidXOffEdge]
    simp only [Matrix.of_apply, hne, ↓reduceIte, hedge]
    exact ne_of_gt (submonoidEps_pos hG_ne)
  · have heq : submonoidTargetExp hG_ne =
        ![submonoidMOp hG_ne * submonoidTargetExp hG_ne 1 * submonoidMOp hG_ne,
          submonoidTargetExp hG_ne 1] := by
      ext l i j
      fin_cases l
      · change (submonoidTargetExp hG_ne 0) i j =
          (submonoidMOp hG_ne * submonoidTargetExp hG_ne 1 * submonoidMOp hG_ne) i j
        rw [submonoidTargetExp_row0_eq_conj hG_ne]
      · rfl
    rw [heq]
    refine isIrreducible_of_simple_diag_and_connected
      (submonoidMVec_pos hG_ne) (submonoidMVec_injective hG_ne)
      (isFaithful_submonoidTargetExp hG_ne hG_pos 1).1 i₀ (hpath fun k hk => ?_)
    change ((submonoidBYReal hG_ne ⟨k, _⟩ ⟨k + 1, hk⟩ : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    unfold submonoidBYReal
    have hne : (⟨k, by omega⟩ : Fin d) ≠ ⟨k + 1, hk⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hedge : isSubmonoidYOffEdge (⟨k, by omega⟩ : Fin d) ⟨k + 1, hk⟩ = true := by
      simp [isSubmonoidYOffEdge]
    simp only [Matrix.of_apply, hne, ↓reduceIte, hedge]
    exact ne_of_gt (submonoidDelta_pos hG_ne hG_pos)

/-! ### Root Fidelity Equality, Strict `< 1` Bound, and Impossibility of `n → m` for `m > n` -/

lemma submonoid_root_fidelity_eq {G : Finset ℕ} (hG_ne : G.Nonempty) :
    Matrix.trace (submonoidTargetExp hG_ne 1 * submonoidMOp hG_ne) =
      Matrix.trace (submonoidSourceExp hG_ne 1 * submonoidMOp hG_ne) := by
  unfold submonoidMOp
  simp only [Matrix.trace, Matrix.diag, mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [submonoidTargetExp, submonoidSourceExp, submonoidBYReal, submonoidBXReal]

lemma submonoid_root_fidelity_bounds {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    let F_C := Matrix.trace (submonoidSourceExp hG_ne 1 * submonoidMOp hG_ne)
    F_C = (F_C.re : ℂ) ∧ 0 < F_C.re ∧ F_C.re < 1 := by
  intro F_C
  let d := submonoidDim hG_ne
  have hd_ge4 : 4 ≤ d := submonoidDim_ge_four hG_ne hG_pos
  have hd_pos : 0 < d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let F : ℝ := (1 / (d : ℝ)) * ∑ x : Fin d, submonoidMVec hG_ne x
  have hFC_eq : F_C = (F : ℂ) := by
    dsimp [F_C, F, submonoidSourceExp, submonoidMOp]
    simp only [Matrix.trace, Matrix.diag, mul_diagonal,
      Matrix.map_apply, submonoidBXReal, Matrix.of_apply, ↓reduceIte]
    push_cast
    rw [Finset.mul_sum]
  have hF_re : F_C.re = F := by rw [hFC_eq, Complex.ofReal_re]
  have hF_pos : 0 < F :=
    mul_pos (by positivity)
      (Finset.sum_pos (fun x _ => submonoidMVec_pos hG_ne x) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩)
  -- Cauchy-Schwarz variance identity: `∑ x, (m_x - F)² = d * (1 - F²)`:
  have hsum_sq : (∑ x : Fin d, (submonoidMVec hG_ne x) ^ 2) = (d : ℝ) := by
    have hterm : ∀ x : Fin d,
        (submonoidMVec hG_ne x) ^ 2 = submonoidCSq hG_ne * (4 : ℝ)⁻¹ ^ (x : ℕ) := by
      intro x
      rw [sq, submonoidMVec_mul]
      have h24 : (2 : ℝ) ^ ((x : ℕ) + (x : ℕ)) = (4 : ℝ) ^ (x : ℕ) := by
        rw [← two_mul, pow_mul]; norm_num
      rw [h24, div_eq_mul_inv, inv_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    change submonoidCSq hG_ne * geomFourSum d = (d : ℝ)
    unfold submonoidCSq
    exact div_mul_cancel₀ (d : ℝ) (ne_of_gt (geomFourSum_pos hd_pos))
  have hsum_m : (∑ x : Fin d, submonoidMVec hG_ne x) = (d : ℝ) * F := by
    dsimp [F]; field_simp [ne_of_gt hdR_pos]
  have hvar_eq : (∑ x : Fin d, (submonoidMVec hG_ne x - F) ^ 2) = (d : ℝ) * (1 - F ^ 2) := by
    have hexp : ∀ x : Fin d,
        (submonoidMVec hG_ne x - F) ^ 2 =
        (submonoidMVec hG_ne x) ^ 2 - 2 * F * submonoidMVec hG_ne x + F ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sq, hsum_m]
    ring
  let x₀ : Fin d := ⟨0, by omega⟩
  let x₁ : Fin d := ⟨1, by omega⟩
  have h01_ne : submonoidMVec hG_ne x₀ ≠ submonoidMVec hG_ne x₁ := fun h => by
    have hval := congrArg Fin.val (submonoidMVec_injective hG_ne h)
    dsimp [x₀, x₁] at hval
    omega
  have hvar_pos : 0 < ∑ x : Fin d, (submonoidMVec hG_ne x - F) ^ 2 := by
    by_cases h0F : submonoidMVec hG_ne x₀ = F
    · have h1F : submonoidMVec hG_ne x₁ - F ≠ 0 :=
        sub_ne_zero.mpr (fun h => h01_ne (h0F.trans h.symm))
      exact Finset.sum_pos' (fun x _ => sq_nonneg _)
        ⟨x₁, Finset.mem_univ x₁, sq_pos_of_ne_zero h1F⟩
    · exact Finset.sum_pos' (fun x _ => sq_nonneg _)
        ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero (sub_ne_zero.mpr h0F)⟩
  rw [hvar_eq] at hvar_pos
  have h1F2_pos : 0 < 1 - F ^ 2 := (mul_pos_iff_of_pos_left hdR_pos).mp hvar_pos
  have hF_lt1 : F < 1 := by nlinarith
  rw [hF_re]
  exact ⟨hFC_eq, hF_pos, hF_lt1⟩

/-- Root-fidelity monotonicity rules out producing `m > n` copies of `Y_S` from `n` copies of `X_S`! -/
theorem not_exactConvertible_submonoid_gt {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n m : ℕ} (hnm : n < m) :
    ¬ ExactConvertible (expTensorPow (submonoidSourceExp hG_ne) n)
        (expTensorPow (submonoidTargetExp hG_ne) m) := by
  rintro ⟨Φ, hΦ⟩
  let X := submonoidSourceExp hG_ne
  let Y := submonoidTargetExp hG_ne
  let M := submonoidMOp hG_ne
  let M_inv := submonoidMOpInv hG_ne
  have hM_H : M.IsHermitian := isHermitian_diagonal_real (submonoidMVec hG_ne)
  have hMinv_pd : IsPD M_inv :=
    isPD_diagonal_real (fun x => inv_pos.mpr (submonoidMVec_pos hG_ne x))
  have hMn_H : ∀ k : ℕ, (matTensorPow M k).IsHermitian := by
    intro k
    induction k with
    | zero => exact isHermitian_one
    | succ k ih => exact isHermitian_matTensor ih hM_H
  have hMinv_pow_pd : ∀ k : ℕ, IsPD (matTensorPow M_inv k) := by
    intro k
    induction k with
    | zero => exact isPD_one 1
    | succ k ih => exact ih.matTensor hMinv_pd
  have hM_pow_one : ∀ d_k : ℕ, ∀ k : ℕ,
      matTensorPow (1 : Matrix (Fin d_k) (Fin d_k) ℂ) k = 1 := by
    intro d_k k
    induction k with
    | zero => rfl
    | succ k ih => change matTensorPow 1 k ⊗ₘ 1 = 1; rw [ih, matTensor_one]
  have hMN_m : matTensorPow M m * matTensorPow M_inv m = 1 := by
    rw [matTensorPow_mul, (submonoidMOp_mul_inv hG_ne).1, hM_pow_one]
  have hNM_m : matTensorPow M_inv m * matTensorPow M m = 1 := by
    rw [matTensorPow_mul, (submonoidMOp_mul_inv hG_ne).2, hM_pow_one]
  have hρ0 : matTensorPow M n * matTensorPow (X 1) n * matTensorPow M n = matTensorPow (X 0) n := by
    rw [matTensorPow_mul, matTensorPow_mul]
    congr 1
    exact (submonoidSourceExp_row0_eq_conj hG_ne).symm
  have hσ0 : matTensorPow M m * matTensorPow (Y 1) m * matTensorPow M m = matTensorPow (Y 0) m := by
    rw [matTensorPow_mul, matTensorPow_mul]
    congr 1
    exact (submonoidTargetExp_row0_eq_conj hG_ne).symm
  have hmono := root_fidelity_monotone_cptp Φ
    (((isFaithful_submonoidSourceExp hG_ne).tensorPow n 1).1.isPSD)
    (hMn_H n) (hMn_H m) (hMinv_pow_pd m).isPSD hMN_m hNM_m hρ0 hσ0 (hΦ 0) (hΦ 1)
  have htr_pow : ∀ (A B : Matrix (Fin (submonoidDim hG_ne)) (Fin (submonoidDim hG_ne)) ℂ) (k : ℕ),
      Matrix.trace (matTensorPow A k * matTensorPow B k) = (Matrix.trace (A * B)) ^ k := by
    intro A B k
    rw [matTensorPow_mul, matTensorPow_trace]
  dsimp [expTensorPow, X, Y] at hmono
  rw [htr_pow, htr_pow, submonoid_root_fidelity_eq hG_ne] at hmono
  obtain ⟨hFC_eq, hF_pos, hF_lt1⟩ := submonoid_root_fidelity_bounds hG_ne hG_pos
  let F := (Matrix.trace (X 1 * M)).re
  change Matrix.trace (X 1 * M) = (F : ℂ) at hFC_eq
  rw [hFC_eq, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re] at hmono
  have hlt : F ^ m < F ^ n := pow_lt_pow_right_of_lt_one₀ hF_pos hF_lt1 hnm
  linarith

/-! ## 4. Universal Catalytic Dimension Lower Bound (`minCatDim S n ≤ d_c` — `additive spectra §3`) -/

lemma submonoidBXReal_step_le_two {G : Finset ℕ} (hG_ne : G.Nonempty)
    {i j : Fin (submonoidDim hG_ne)} (h : submonoidBXReal hG_ne i j ≠ 0) :
    (j : ℕ) ≤ (i : ℕ) + 2 ∧ ((j : ℕ) = (i : ℕ) + 2 → (i : ℕ) ∈ insert 0 G) := by
  unfold submonoidBXReal at h
  simp only [Matrix.of_apply] at h
  by_cases hij : i = j
  · subst hij; omega
  · simp only [hij, ↓reduceIte] at h
    by_cases hedge : isSubmonoidXOffEdge G i j = true
    · simp only [isSubmonoidXOffEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hedge
      refine ⟨by omega, fun h2 => ?_⟩
      rcases hedge with ((h1 | h1) | ⟨_, hm⟩) | ⟨h4, _⟩
      · omega
      · omega
      · exact hm
      · omega
    · simp [hedge] at h

/-- Support propagation under diagonal-intertwining `CPTPMap`: if every Kraus operator commutes with
    `diagonal (fun p => (mTot p : ℂ))`, then `(Φ.apply R) p₁ p₂ ≠ 0` forces a nonzero source entry
    `R q₁ q₂ ≠ 0` with `mTot q₁ = mTot p₁` and `mTot q₂ = mTot p₂`! -/
lemma exists_intertwined_source_entry_of_apply_ne_zero {D : ℕ}
    (Φ : CPTPMap D D) (mTot : Fin D → ℝ)
    (hInter : ∀ k : Fin Φ.r,
      diagonal (fun p => (mTot p : ℂ)) * Φ.K k = Φ.K k * diagonal (fun p => (mTot p : ℂ)))
    {R : Matrix (Fin D) (Fin D) ℂ} {p₁ p₂ : Fin D}
    (hnz : (Φ.apply R) p₁ p₂ ≠ 0) :
    ∃ q₁ q₂ : Fin D, mTot q₁ = mTot p₁ ∧ mTot q₂ = mTot p₂ ∧ R q₁ q₂ ≠ 0 := by
  have hK_eig : ∀ (k : Fin Φ.r) (a b : Fin D), Φ.K k a b ≠ 0 → mTot a = mTot b := by
    intro k a b hab
    have h1 := congrFun (congrFun (hInter k) a) b
    rw [diagonal_mul, mul_diagonal] at h1
    have hC : (mTot a : ℂ) = (mTot b : ℂ) := by
      apply mul_right_cancel₀ hab
      rw [h1, mul_comm]
    exact Complex.ofReal_injective hC
  unfold CPTPMap.apply at hnz
  rw [Matrix.sum_apply] at hnz
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  simp only [Matrix.mul_apply, conjTranspose_apply] at hk
  obtain ⟨q₂, _, hq₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.sum_mul] at hq₂
  obtain ⟨q₁, _, hq₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq₂
  have hK1 : Φ.K k p₁ q₁ ≠ 0 := fun h0 => hq₁ (by simp [h0])
  have hR12 : R q₁ q₂ ≠ 0 := fun h0 => hq₁ (by simp [h0])
  have hK2 : Φ.K k p₂ q₂ ≠ 0 := fun h0 => hq₁ (by simp [h0])
  exact ⟨q₁, q₂, (hK_eig k p₁ q₁ hK1).symm, (hK_eig k p₂ q₂ hK2).symm, hR12⟩

/-- **Faithful Quantum Catalyst Dimension Lower Bound (`additive spectra §3`)**:
    For every `n ≥ 1` and every faithful catalyst `K : Experiment 2 d_c` enabling
    `ExactConvertible (expTensorPow X_S n ⊗ₑ K) (expTensorPow Y_S n ⊗ₑ K)`,
    `minCatDim (AddSubmonoid.closure ↑G) n ≤ d_c`! -/
theorem minCatDim_le_of_faithful_catalyst {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n d_c : ℕ} (_hn : 0 < n) (hd_c : 0 < d_c)
    (K : Experiment 2 d_c) (hK : IsFaithfulExperiment K)
    (hconv : CatalyticConvertibleWith
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) n) K) :
    minCatDim (AddSubmonoid.closure (G : Set ℕ)) n ≤ d_c := by
  let S := AddSubmonoid.closure (G : Set ℕ)
  let d := submonoidDim hG_ne
  have hd_ge4 : 4 ≤ d := submonoidDim_ge_four hG_ne hG_pos
  let X := submonoidSourceExp hG_ne
  let Y := submonoidTargetExp hG_ne
  -- Step 1: Diagonalize `M_K` via `rotateCatalyst K U`:
  obtain ⟨MK, _, hMK_pd, _, _, _, hK0_eq, _⟩ :=
    exists_geomMean_intertwiner (hK 0).1 (hK 1).1
  let U : Matrix (Fin d_c) (Fin d_c) ℂ := hMK_pd.1.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMK_pd.1.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMK_pd.1.eigenvectorUnitary
  let KR := rotateCatalyst K U
  obtain ⟨Φ, hΦ⟩ := rotateCatalyst_convertible hU_star hU_mul hconv
  dsimp only [expTensor] at hΦ
  let μ : Fin d_c → ℝ := hMK_pd.1.eigenvalues
  have hμ_pos : ∀ r : Fin d_c, 0 < μ r := fun r => eigenvalues_pos_of_isPD hMK_pd r
  let DK : Matrix (Fin d_c) (Fin d_c) ℂ := diagonal (fun r => (μ r : ℂ))
  let DK_inv : Matrix (Fin d_c) (Fin d_c) ℂ := diagonal (fun r => (((μ r)⁻¹ : ℝ) : ℂ))
  have hDK_mul : DK * DK_inv = 1 ∧ DK_inv * DK = 1 := by
    constructor <;> (
      dsimp [DK, DK_inv]; rw [diagonal_mul_diagonal]
      ext r s
      by_cases h : r = s
      · subst h
        have hne : (μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hμ_pos r))
        push_cast; simp [mul_inv_cancel₀ hne, inv_mul_cancel₀ hne]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h])
  have hU_MK : Uᴴ * MK * U = DK := by
    have hspec : MK = U * DK * Uᴴ := (hermFuncCalc_id hMK_pd.1).symm
    calc
      Uᴴ * MK * U
          = Uᴴ * (U * DK * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * DK * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = DK := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hKR0_eq : DK * KR 1 * DK = KR 0 := by
    dsimp [KR, rotateCatalyst]
    rw [← hU_MK]
    calc
      (Uᴴ * MK * U) * (Uᴴ * K 1 * U) * (Uᴴ * MK * U)
          = Uᴴ * (MK * (U * Uᴴ) * K 1 * (U * Uᴴ) * MK) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (MK * K 1 * MK) * U := by rw [hU_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Uᴴ * K 0 * U := by rw [hK0_eq]
  have hKR1_pd : IsPD (KR 1) := by
    have h1 : KR 1 = Uᴴ * K 1 * (Uᴴ)ᴴ := by dsimp [KR, rotateCatalyst]; simp
    rw [h1]
    refine ⟨((hK 1).1.isPSD.conj Uᴴ).1, fun v hv => ?_⟩
    rw [vecQuad_conj, conjTranspose_conjTranspose]
    apply (hK 1).1.2 (U *ᵥ v)
    intro hz; apply hv
    calc
      v = (Uᴴ * U) *ᵥ v := by rw [hU_star, one_mulVec]
      _ = Uᴴ *ᵥ (U *ᵥ v) := (mulVec_mulVec v Uᴴ U).symm
      _ = 0 := by rw [hz, mulVec_zero]
  -- Step 2: Intertwining of `Φ.K k` with the diagonal operator `M_tot = diagonal mTot`:
  let mPow : Fin (d ^ n) → ℝ := fun u =>
    ∏ t : Fin n, submonoidMVec hG_ne ((tupleFinEquiv d n).symm u t)
  let mTot : Fin (d ^ n * d_c) → ℝ := fun p =>
    mPow (finProdFinEquiv.symm p).1 * μ (finProdFinEquiv.symm p).2
  have hmPow_pos : ∀ u : Fin (d ^ n), 0 < mPow u := fun u =>
    Finset.prod_pos fun t _ => submonoidMVec_pos hG_ne _
  have hmTot_pos : ∀ p : Fin (d ^ n * d_c), 0 < mTot p := fun p =>
    mul_pos (hmPow_pos _) (hμ_pos _)
  let M_tot : Matrix (Fin (d ^ n * d_c)) (Fin (d ^ n * d_c)) ℂ :=
    diagonal (fun p => (mTot p : ℂ))
  let N_tot : Matrix (Fin (d ^ n * d_c)) (Fin (d ^ n * d_c)) ℂ :=
    diagonal (fun p => (((mTot p)⁻¹ : ℝ) : ℂ))
  have hMtot_tensor : M_tot = matTensorPow (submonoidMOp hG_ne) n ⊗ₘ DK := by
    dsimp [M_tot, mTot, submonoidMOp, DK]
    rw [matTensorPow_diagonal_real (submonoidMVec hG_ne) n,
      ← diagonal_matTensor_diagonal_real mPow μ]
  have hMN : M_tot * N_tot = 1 ∧ N_tot * M_tot = 1 := by
    constructor <;> (
      dsimp [M_tot, N_tot]; rw [diagonal_mul_diagonal]
      ext p q
      by_cases h : p = q
      · subst h
        have hne : (mTot p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hmTot_pos p))
        push_cast; simp [mul_inv_cancel₀ hne, inv_mul_cancel₀ hne]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h])
  have hρ0 : M_tot * (expTensorPow X n 1 ⊗ₘ KR 1) * M_tot = expTensorPow X n 0 ⊗ₘ KR 0 := by
    rw [hMtot_tensor, matTensor_mul, matTensor_mul, hKR0_eq]
    congr 1
    dsimp [expTensorPow]
    rw [matTensorPow_mul, matTensorPow_mul, ← submonoidSourceExp_row0_eq_conj hG_ne]
  have hσ0 : M_tot * (expTensorPow Y n 1 ⊗ₘ KR 1) * M_tot = expTensorPow Y n 0 ⊗ₘ KR 0 := by
    rw [hMtot_tensor, matTensor_mul, matTensor_mul, hKR0_eq]
    congr 1
    dsimp [expTensorPow]
    rw [matTensorPow_mul, matTensorPow_mul, ← submonoidTargetExp_row0_eq_conj hG_ne]
  have hfeq : (Matrix.trace ((expTensorPow Y n 1 ⊗ₘ KR 1) * M_tot)).re =
      (Matrix.trace ((expTensorPow X n 1 ⊗ₘ KR 1) * M_tot)).re := by
    rw [hMtot_tensor, matTensor_mul, matTensor_mul, matTensor_trace, matTensor_trace]
    dsimp [expTensorPow]
    rw [matTensorPow_mul, matTensorPow_mul, matTensorPow_trace, matTensorPow_trace,
      submonoid_root_fidelity_eq hG_ne]
  have hInter : ∀ k : Fin Φ.r, M_tot * Φ.K k = Φ.K k * M_tot :=
    kraus_intertwining_of_fidelity_eq Φ
      ((((isFaithful_submonoidSourceExp hG_ne).tensorPow n 1).1).matTensor hKR1_pd)
      (isHermitian_diagonal_real mTot) (isHermitian_diagonal_real mTot)
      (isPD_diagonal_real (fun p => inv_pos.mpr (hmTot_pos p)))
      hMN.1 hMN.2 hρ0 hσ0 (hΦ 0) (hΦ 1) hfeq
  -- Step 3: Active ratio maximum `Γ = max {μ r / μ s | KR 1 r s ≠ 0}` and active left set `T_idx`:
  let activePairs : Finset (Fin d_c × Fin d_c) :=
    Finset.univ.filter (fun rs => KR 1 rs.1 rs.2 ≠ 0)
  let r₀ : Fin d_c := ⟨0, hd_c⟩
  have hr₀_nz : KR 1 r₀ r₀ ≠ 0 := by
    intro h0
    have hpos : 0 < (KR 1 r₀ r₀).re := by
      have hne : (Pi.single r₀ (1 : ℂ) : Fin d_c → ℂ) ≠ 0 := by
        intro h
        have h1 := congrFun h r₀
        simp only [Pi.single_eq_same, Pi.zero_apply] at h1
        exact one_ne_zero h1
      have h := hKR1_pd.2 (Pi.single r₀ 1) hne
      rwa [vecQuad_stdBasis] at h
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hact_ne : activePairs.Nonempty :=
    ⟨(r₀, r₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_nz⟩⟩
  obtain ⟨rs_max, hrs_max_mem, hrs_max_ge⟩ :=
    Finset.exists_max_image activePairs (fun rs => μ rs.1 / μ rs.2) hact_ne
  let Γ : ℝ := μ rs_max.1 / μ rs_max.2
  have hΓ_pos : 0 < Γ := div_pos (hμ_pos _) (hμ_pos _)
  let T_idx : Finset (Fin d_c) :=
    Finset.univ.filter (fun r => ∃ s : Fin d_c, KR 1 r s ≠ 0 ∧ μ r / μ s = Γ)
  have hrmax_in_T : rs_max.1 ∈ T_idx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rs_max.2,
      (Finset.mem_filter.mp hrs_max_mem).2, rfl⟩
  have hT_le : T_idx.card ≤ d_c := by simpa using Finset.card_le_univ T_idx
  -- Helper formula for `mPow (tupleFinEquiv d n x)`:
  let c_pow : ℝ := (Real.sqrt (submonoidCSq hG_ne)) ^ n
  have hc_pow_pos : 0 < c_pow := pow_pos (Real.sqrt_pos.mpr (submonoidCSq_pos hG_ne)) n
  have hmPow_eq : ∀ x : Fin n → Fin d,
      mPow (tupleFinEquiv d n x) = c_pow / (2 : ℝ) ^ (∑ t : Fin n, (x t : ℕ)) := by
    intro x
    dsimp [mPow, c_pow]
    rw [Equiv.symm_apply_apply]
    unfold submonoidMVec
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
  -- Step 4: For every `r ∈ T_idx`, probe `(u* = (1,...,1), r)` vs `(v* = (3,...,3), s)`:
  have hStep : ∀ r ∈ T_idx, ∃ r' ∈ T_idx, ∃ s_val ∈ S,
      (2 : ℝ) ^ n * μ r' = (2 : ℝ) ^ s_val * μ r := by
    intro r hr
    obtain ⟨s, hrs_nz, hrs_Γ⟩ := (Finset.mem_filter.mp hr).2
    let u_star : Fin n → Fin d := fun _ => ⟨1, by omega⟩
    let v_star : Fin n → Fin d := fun _ => ⟨3, by omega⟩
    let p₁ : Fin (d ^ n * d_c) := finProdFinEquiv (tupleFinEquiv d n u_star, r)
    let p₂ : Fin (d ^ n * d_c) := finProdFinEquiv (tupleFinEquiv d n v_star, s)
    have hY_nz : (expTensorPow Y n 1 ⊗ₘ KR 1) p₁ p₂ ≠ 0 := by
      dsimp [p₁, p₂, expTensorPow]
      rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        matTensorPow_tuple_apply]
      have h13 : Y 1 ⟨1, by omega⟩ ⟨3, by omega⟩ ≠ 0 := by
        change ((submonoidBYReal hG_ne ⟨1, _⟩ ⟨3, _⟩ : ℝ) : ℂ) ≠ 0
        rw [Complex.ofReal_ne_zero]
        unfold submonoidBYReal
        have hne13 : (⟨1, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hedge13 : isSubmonoidYOffEdge (⟨1, by omega⟩ : Fin d) ⟨3, by omega⟩ = true := by
          simp [isSubmonoidYOffEdge]
        simp only [Matrix.of_apply, hne13, ↓reduceIte, hedge13]
        exact ne_of_gt (submonoidDelta_pos hG_ne hG_pos)
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => h13) hrs_nz
    rw [← hΦ 1] at hY_nz
    obtain ⟨q₁, q₂, hmq₁, hmq₂, hX_nz⟩ :=
      exists_intertwined_source_entry_of_apply_ne_zero Φ mTot hInter hY_nz
    obtain ⟨⟨u_src, r'⟩, rfl⟩ := finProdFinEquiv.surjective q₁
    obtain ⟨⟨v_src, s'⟩, rfl⟩ := finProdFinEquiv.surjective q₂
    obtain ⟨x, rfl⟩ := (tupleFinEquiv d n).surjective u_src
    obtain ⟨y, rfl⟩ := (tupleFinEquiv d n).surjective v_src
    change (matTensorPow (X 1) n ⊗ₘ KR 1)
      (finProdFinEquiv (tupleFinEquiv d n x, r'))
      (finProdFinEquiv (tupleFinEquiv d n y, s')) ≠ 0 at hX_nz
    rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      matTensorPow_tuple_apply] at hX_nz
    have hX_prod_nz : (∏ t : Fin n, X 1 (x t) (y t)) ≠ 0 := fun h0 => hX_nz (by rw [h0, zero_mul])
    have hKR_rs'_nz : KR 1 r' s' ≠ 0 := fun h0 => hX_nz (by rw [h0, mul_zero])
    have hBX_t : ∀ t : Fin n, submonoidBXReal hG_ne (x t) (y t) ≠ 0 := by
      intro t h0
      apply (Finset.prod_ne_zero_iff.mp hX_prod_nz) t (Finset.mem_univ t)
      change ((submonoidBXReal hG_ne (x t) (y t) : ℝ) : ℂ) = 0
      simp [h0]
    have hstep_t : ∀ t : Fin n, (y t : ℕ) ≤ (x t : ℕ) + 2 ∧
        ((y t : ℕ) = (x t : ℕ) + 2 → (x t : ℕ) ∈ insert 0 G) :=
      fun t => submonoidBXReal_step_le_two hG_ne (hBX_t t)
    -- Extract the two spectral equations from `hmq₁` and `hmq₂`:
    dsimp [mTot, p₁, p₂] at hmq₁ hmq₂
    simp only [Equiv.symm_apply_apply] at hmq₁ hmq₂
    rw [hmPow_eq x, hmPow_eq u_star] at hmq₁
    rw [hmPow_eq y, hmPow_eq v_star] at hmq₂
    have hsum_u : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
    have hsum_v : (∑ _ : Fin n, (3 : ℕ)) = 3 * n := by simp [mul_comm]
    dsimp [u_star] at hmq₁
    dsimp [v_star] at hmq₂
    rw [hsum_u] at hmq₁
    rw [hsum_v] at hmq₂
    let sx : ℕ := ∑ t : Fin n, (x t : ℕ)
    let sy : ℕ := ∑ t : Fin n, (y t : ℕ)
    have hEq1 : (2 : ℝ) ^ n * μ r' = (2 : ℝ) ^ sx * μ r := by
      have hp1 : (2 : ℝ) ^ sx ≠ 0 := by positivity
      have hp2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hc_ne : c_pow ≠ 0 := ne_of_gt hc_pow_pos
      change (c_pow / (2 : ℝ) ^ sx) * μ r' = (c_pow / (2 : ℝ) ^ n) * μ r at hmq₁
      field_simp [hp1, hp2, hc_ne] at hmq₁
      linarith
    have hEq2 : (2 : ℝ) ^ (3 * n) * μ s' = (2 : ℝ) ^ sy * μ s := by
      have hp1 : (2 : ℝ) ^ sy ≠ 0 := by positivity
      have hp2 : (2 : ℝ) ^ (3 * n) ≠ 0 := by positivity
      have hc_ne : c_pow ≠ 0 := ne_of_gt hc_pow_pos
      change (c_pow / (2 : ℝ) ^ sy) * μ s' = (c_pow / (2 : ℝ) ^ (3 * n)) * μ s at hmq₂
      field_simp [hp1, hp2, hc_ne] at hmq₂
      linarith
    -- Maximality of `Γ` and `sy ≤ sx + 2 * n` force `sy = sx + 2 * n` and `μ r' / μ s' = Γ`:
    have hrat_le : μ r' / μ s' ≤ Γ :=
      hrs_max_ge (r', s') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKR_rs'_nz⟩)
    have hsy_le : sy ≤ sx + 2 * n := by
      have hle_sum : (∑ t : Fin n, (y t : ℕ)) ≤ ∑ t : Fin n, ((x t : ℕ) + 2) :=
        Finset.sum_le_sum fun t _ => (hstep_t t).1
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm n 2] at hle_sum
      exact hle_sum
    have hcross : (μ r' / μ s') * (2 : ℝ) ^ sy = Γ * (2 : ℝ) ^ (sx + 2 * n) := by
      have h3n : 3 * n = n + 2 * n := by omega
      have hμs_ne : μ s ≠ 0 := ne_of_gt (hμ_pos s)
      have hμs'_ne : μ s' ≠ 0 := ne_of_gt (hμ_pos s')
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [← hrs_Γ, pow_add]
      rw [h3n, pow_add] at hEq2
      have hprod : ((2 : ℝ) ^ n * μ r') * ((2 : ℝ) ^ sy * μ s) =
          ((2 : ℝ) ^ sx * μ r) * (((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n)) * μ s') := by
        rw [hEq1, ← hEq2]
      have hcancel : μ r' * (2 : ℝ) ^ sy * μ s =
          μ s' * μ r * ((2 : ℝ) ^ sx * (2 : ℝ) ^ (2 * n)) :=
        mul_left_cancel₀ h2n_ne (by linarith [hprod])
      field_simp [hμs_ne, hμs'_ne]
      linarith [hcancel]
    have hpow_sy_le : (2 : ℝ) ^ sy ≤ (2 : ℝ) ^ (sx + 2 * n) :=
      pow_le_pow_right₀ (by norm_num) hsy_le
    have hsy_eq : sy = sx + 2 * n := by
      by_contra hne_sy
      have hlt_sy : sy < sx + 2 * n := lt_of_le_of_ne hsy_le hne_sy
      have hpow_lt : (2 : ℝ) ^ sy < (2 : ℝ) ^ (sx + 2 * n) :=
        pow_lt_pow_right₀ (by norm_num) hlt_sy
      have h1 : (μ r' / μ s') * (2 : ℝ) ^ sy ≤ Γ * (2 : ℝ) ^ sy :=
        mul_le_mul_of_nonneg_right hrat_le (by positivity)
      have h2 : Γ * (2 : ℝ) ^ sy < Γ * (2 : ℝ) ^ (sx + 2 * n) :=
        mul_lt_mul_of_pos_left hpow_lt hΓ_pos
      linarith
    have hrat_eq : μ r' / μ s' = Γ := by
      rw [hsy_eq] at hcross
      have hp_ne : (2 : ℝ) ^ (sx + 2 * n) ≠ 0 := by positivity
      exact mul_right_cancel₀ hp_ne hcross
    have hr'_in_T : r' ∈ T_idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s', hKR_rs'_nz, hrat_eq⟩
    -- Every coordinate `t` achieves equality `(y t : ℕ) = (x t : ℕ) + 2`, so `(x t : ℕ) ∈ insert 0 G ⊆ S`!
    have hall_L : ∀ t : Fin n, (x t : ℕ) ∈ S := by
      intro t
      have hsum_zero : (∑ u : Fin n, (((x u : ℕ) + 2) - (y u : ℕ))) = 0 := by
        have h1 : (∑ u : Fin n, (((x u : ℕ) + 2) - (y u : ℕ))) + sy = sx + 2 * n := by
          dsimp [sy, sx]
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ u : Fin n, ((x u : ℕ) + 2 - (y u : ℕ)) + (y u : ℕ) = (x u : ℕ) + 2 :=
            fun u => Nat.sub_add_cancel (hstep_t u).1
          simp_rw [hpt]
          simp [Finset.sum_add_distrib, mul_comm]
        omega
      have ht_zero : ((x t : ℕ) + 2) - (y t : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp
          hsum_zero t (Finset.mem_univ t)
      have ht_eq : (y t : ℕ) = (x t : ℕ) + 2 := by
        have hle_t := (hstep_t t).1; omega
      have hmemL := (hstep_t t).2 ht_eq
      rcases Finset.mem_insert.mp hmemL with h0 | hg
      · rw [h0]; exact AddSubmonoid.zero_mem S
      · exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr hg)
    have hsx_S : sx ∈ S := sum_mem fun t _ => hall_L t
    exact ⟨r', hr'_in_T, sx, hsx_S, hEq1⟩
  -- Step 5: Pigeonhole cycle extraction on the finite set `T_idx` (`|T_idx| ≤ d_c`):
  let nextT : T_idx → T_idx := fun u =>
    ⟨Classical.choose (hStep u.1 u.2), (Classical.choose_spec (hStep u.1 u.2)).1⟩
  let stepS : T_idx → ℕ := fun u =>
    Classical.choose (Classical.choose_spec (hStep u.1 u.2)).2
  have hstepS_mem : ∀ u : T_idx, stepS u ∈ S := fun u =>
    (Classical.choose_spec (Classical.choose_spec (hStep u.1 u.2)).2).1
  have hstep_eq : ∀ u : T_idx,
      (2 : ℝ) ^ n * μ (nextT u).1 = (2 : ℝ) ^ (stepS u) * μ u.1 := fun u =>
    (Classical.choose_spec (Classical.choose_spec (hStep u.1 u.2)).2).2
  let u₀ : T_idx := ⟨rs_max.1, hrmax_in_T⟩
  let orb : ℕ → T_idx := fun m => nextT^[m] u₀
  have horb_succ : ∀ m : ℕ, orb (m + 1) = nextT (orb m) :=
    fun m => Function.iterate_succ_apply' nextT m u₀
  have hiter_eq : ∀ (base m : ℕ),
      (2 : ℝ) ^ (m * n) * μ (orb (base + m)).1 =
      (2 : ℝ) ^ (∑ t ∈ Finset.range m, stepS (orb (base + t))) * μ (orb base).1 := by
    intro base m
    induction m with
    | zero => simp
    | succ m ih =>
      have hadd : base + (m + 1) = (base + m) + 1 := by omega
      rw [hadd, horb_succ (base + m), Finset.sum_range_succ, Nat.succ_mul, pow_add, pow_add]
      calc
        ((2 : ℝ) ^ (m * n) * (2 : ℝ) ^ n) * μ (nextT (orb (base + m))).1
            = (2 : ℝ) ^ (m * n) * ((2 : ℝ) ^ n * μ (nextT (orb (base + m))).1) := by ring
        _ = (2 : ℝ) ^ (m * n) * ((2 : ℝ) ^ (stepS (orb (base + m))) * μ (orb (base + m)).1) := by
              rw [hstep_eq]
        _ = (2 : ℝ) ^ (stepS (orb (base + m))) * ((2 : ℝ) ^ (m * n) * μ (orb (base + m)).1) := by
              ring
        _ = ((2 : ℝ) ^ (∑ t ∈ Finset.range m, stepS (orb (base + t))) *
              (2 : ℝ) ^ (stepS (orb (base + m)))) * μ (orb base).1 := by
              rw [ih]; ring
  let orbFin : Fin (T_idx.card + 1) → T_idx := fun i => orb i.1
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt orbFin (by simp [Fintype.card_coe])
  have hcycle : ∃ (base k : ℕ), 0 < k ∧ k ≤ T_idx.card ∧ orb (base + k) = orb base := by
    have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij_ne
    rcases lt_or_gt_of_ne hne_val with h1 | h2
    · refine ⟨i.1, j.1 - i.1, by omega, by omega, ?_⟩
      have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
      rw [hadd]
      exact hij_eq.symm
    · refine ⟨j.1, i.1 - j.1, by omega, by omega, ?_⟩
      have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
      rw [hadd]
      exact hij_eq
  obtain ⟨base, k, hk_pos, hk_le_T, horb_eq⟩ := hcycle
  have heq_pow := hiter_eq base k
  rw [horb_eq] at heq_pow
  have hpow_R : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (∑ t ∈ Finset.range k, stepS (orb (base + t))) :=
    mul_right_cancel₀ (ne_of_gt (hμ_pos (orb base).1)) heq_pow
  have hpow_N : (2 : ℕ) ^ (k * n) = (2 : ℕ) ^ (∑ t ∈ Finset.range k, stepS (orb (base + t))) := by
    exact_mod_cast hpow_R
  have hkn_eq : k * n = ∑ t ∈ Finset.range k, stepS (orb (base + t)) :=
    Nat.pow_right_injective (by decide) hpow_N
  have hkn_mem : k * n ∈ S := by
    rw [hkn_eq]
    exact sum_mem fun t _ => hstepS_mem (orb (base + t))
  exact le_trans (minCatDim_le_of_mul_mem hk_pos hkn_mem) (le_trans hk_le_T hT_le)

/-- **Universal Quantum Catalyst Dimension Lower Bound (`additive spectra §3`)**:
    For every `n ≥ 1` and **every** pairwise non-orthogonal catalyst `K : Experiment 2 d_c`
    (allowing distinct or singular supports!), activating `X_S^{⊗ n} → Y_S^{⊗ n}` requires
    `minCatDim (AddSubmonoid.closure ↑G) n ≤ d_c`! -/
theorem minCatDim_le_of_nonorthogonal_catalyst {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n d_c : ℕ} (hn : 0 < n)
    (K : Experiment 2 d_c) (hK : IsPairwiseNonOrthogonal K)
    (hconv : CatalyticConvertibleWith
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) n) K) :
    minCatDim (AddSubmonoid.closure (G : Set ℕ)) n ≤ d_c := by
  obtain ⟨d'_c, L, hd'_pos, hd'_le, hL_faith, hL_conv, _⟩ :=
    compress_nonorthogonal_catalyst_to_faithful
      ((isFaithful_submonoidSourceExp hG_ne).tensorPow n)
      ((isFaithful_submonoidTargetExp hG_ne hG_pos).tensorPow n).isValid
      hK hconv
  exact le_trans
    (minCatDim_le_of_faithful_catalyst hG_ne hG_pos hn hd'_pos L hL_faith hL_conv)
    hd'_le

/-- Unassisted conversion `X_S^{⊗ n} → Y_S^{⊗ n}` (`n ≥ 1`) implies `n ∈ AddSubmonoid.closure ↑G`! -/
theorem mem_closure_of_exactConvertible_submonoid {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n : ℕ} (hn : 0 < n)
    (hconv : ExactConvertible
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) n)) :
    n ∈ AddSubmonoid.closure (G : Set ℕ) := by
  let K₁ : Experiment 2 1 := fun _ => 1
  have hK₁_faith : IsFaithfulExperiment K₁ := fun _ =>
    ⟨isPD_one 1, by simp [K₁, Matrix.trace]⟩
  have hle : minCatDim (AddSubmonoid.closure (G : Set ℕ)) n ≤ 1 :=
    minCatDim_le_of_faithful_catalyst hG_ne hG_pos hn (by decide) K₁ hK₁_faith
      (hconv.tensor (ExactConvertible.refl K₁))
  let a := G.min' hG_ne
  have hS_pos : ∃ x ∈ AddSubmonoid.closure (G : Set ℕ), 0 < x :=
    ⟨a, AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.min'_mem G hG_ne)),
     hG_pos a (Finset.min'_mem G hG_ne)⟩
  have hpos := minCatDim_pos hS_pos n
  exact (minCatDim_eq_one_iff hS_pos n).mp (by omega)

/-! ## 5. Zero-Calculus Single-Crossing Doubly-Stochastic Reduction (`geomUniformExp`, `additive spectra §7`) -/

/-- Canonical diagonal geometric-uniform experiment `G_l = (diag(4⁻ʲ / S_l), diag(1 / l))`. -/
def geomUniformExp (l : ℕ) : Experiment 2 l :=
  ![diagonal (fun j : Fin l => (((4 : ℝ)⁻¹ ^ (j : ℕ) / geomFourSum l : ℝ) : ℂ)),
    diagonal (fun _ : Fin l => (((1 : ℝ) / (l : ℝ) : ℝ) : ℂ))]

lemma isFaithful_geomUniformExp {l : ℕ} (hl : 0 < l) :
    IsFaithfulExperiment (geomUniformExp l) := by
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hS : 0 < geomFourSum l := geomFourSum_pos hl
  intro i
  fin_cases i
  · change IsFaithfulState (geomUniformExp l 0)
    refine ⟨isPD_diagonal_real fun j => div_pos (by positivity) hS, ?_⟩
    unfold geomUniformExp
    simp only [Matrix.cons_val_zero, Matrix.trace, Matrix.diag, diagonal_apply_eq,
      ← Complex.ofReal_sum]
    norm_cast
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hS)
  · change IsFaithfulState (geomUniformExp l 1)
    refine ⟨isPD_diagonal_real fun _ => div_pos zero_lt_one hlR, ?_⟩
    change Matrix.trace (diagonal (fun _ : Fin l => (((1 : ℝ) / (l : ℝ) : ℝ) : ℂ))) = 1
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, ← Complex.ofReal_sum]
    norm_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hlR)

lemma geomUniformExp_comm (l : ℕ) :
    geomUniformExp l 0 * geomUniformExp l 1 = geomUniformExp l 1 * geomUniformExp l 0 := by
  unfold geomUniformExp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, diagonal_mul_diagonal]
  congr 1
  ext j
  ring

/-- Complete dephasing converts `submonoidSourceExp` into `geomUniformExp d`! -/
lemma exactConvertible_source_to_geomUniformExp {G : Finset ℕ} (hG_ne : G.Nonempty) :
    ExactConvertible (submonoidSourceExp hG_ne) (geomUniformExp (submonoidDim hG_ne)) := by
  let d := submonoidDim hG_ne
  have hd_pos : 0 < d := by dsimp [d, submonoidDim]; omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  refine ⟨dephaseCPTP d, fun l => ?_⟩
  fin_cases l
  · change (dephaseCPTP d).apply (submonoidSourceExp hG_ne 0) = geomUniformExp d 0
    rw [dephaseCPTP_apply]
    unfold submonoidSourceExp geomUniformExp
    simp only [Matrix.cons_val_zero]
    congr 1
    ext j
    simp only [Matrix.map_apply, submonoidAXReal, submonoidBXReal, Matrix.of_apply, ↓reduceIte]
    congr 1
    unfold submonoidCSq
    change ((d : ℝ) / geomFourSum d / (2 : ℝ) ^ ((j : ℕ) + (j : ℕ))) * (1 / (d : ℝ)) =
      (4 : ℝ)⁻¹ ^ (j : ℕ) / geomFourSum d
    have h24 : (2 : ℝ) ^ ((j : ℕ) + (j : ℕ)) = (4 : ℝ) ^ (j : ℕ) := by
      rw [← two_mul, pow_mul]; norm_num
    rw [h24, inv_pow]
    field_simp [ne_of_gt hdR_pos, ne_of_gt (geomFourSum_pos hd_pos)]
  · change (dephaseCPTP d).apply (submonoidSourceExp hG_ne 1) = geomUniformExp d 1
    rw [dephaseCPTP_apply]
    change diagonal (fun i : Fin d => ((submonoidBXReal hG_ne i i : ℝ) : ℂ)) =
      diagonal (fun _ : Fin d => (((1 : ℝ) / (d : ℝ) : ℝ) : ℂ))
    congr 1; ext i
    simp [submonoidBXReal, d]

/-- **One-Step Zero-Calculus Single-Crossing Doubly-Stochastic Reduction (`additive spectra §7`)**:
    For every `m ≥ 1`, `geomUniformExp (m + 1)` converts exactly to `geomUniformExp m` via
    the composition `classicalKernelCPTP D ∘ classicalKernelCPTP Q`! -/
lemma exactConvertible_geomUniformExp_succ {m : ℕ} (hm : 0 < m) :
    ExactConvertible (geomUniformExp (m + 1)) (geomUniformExp m) := by
  let l := m + 1
  have hl_pos : 0 < l := Nat.succ_pos m
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlR_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  have hSl_pos : 0 < geomFourSum l := geomFourSum_pos hl_pos
  have hSm_pos : 0 < geomFourSum m := geomFourSum_pos hm
  let s : Fin l → ℝ := fun j => (4 : ℝ)⁻¹ ^ (j : ℕ) / geomFourSum l
  let p : Fin m → ℝ := fun k => (4 : ℝ)⁻¹ ^ (k : ℕ) / geomFourSum m
  -- Step 1: Quantile column-stochastic `m × (m + 1)` kernel `Q`:
  let Q : Fin m → Fin l → ℝ := fun k j =>
    if (j : ℕ) = (k : ℕ) then ((m - (k : ℕ) : ℕ) : ℝ) / (m : ℝ)
    else if (j : ℕ) = (k : ℕ) + 1 then (((k : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ)
    else 0
  have hQ_nn : ∀ k j, 0 ≤ Q k j := fun k j => by
    dsimp [Q]; split_ifs <;> positivity
  have hQ_col : ∀ j : Fin l, (∑ k : Fin m, Q k j) = 1 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · rw [Finset.sum_eq_single ⟨0, hm⟩]
      · dsimp [Q]
        simp only [hj0, ↓reduceIte]
        exact div_self (ne_of_gt hmR_pos)
      · intro k _ hk
        have hk_ne : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        dsimp [Q]; split_ifs <;> first | rfl | omega
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · by_cases hjm : (j : ℕ) = m
      · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · dsimp [Q]
          have hne1 : ¬(m = m - 1) := by omega
          have heq2 : m = m - 1 + 1 := by omega
          rw [hjm]
          simp only [hne1, ↓reduceIte]
          have htrue : (m = m - 1 + 1) = True := eq_true heq2
          simp only [htrue, ↓reduceIte]
          have hcast : (((m - 1 + 1 : ℕ) : ℝ) / (m : ℝ)) = 1 := by
            rw [← heq2]; exact div_self (ne_of_gt hmR_pos)
          exact hcast
        · intro k _ hk
          have hk_lt := k.isLt
          have hk_ne : (k : ℕ) ≠ m - 1 := fun h => hk (Fin.ext (by dsimp; exact h))
          dsimp [Q]; split_ifs <;> first | rfl | omega
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · -- Interior column `0 < j < m`: hit by `k₁ = j - 1` and `k₂ = j`:
        have hj_lt_m : (j : ℕ) < m := by have := j.isLt; omega
        let k₁ : Fin m := ⟨(j : ℕ) - 1, by omega⟩
        let k₂ : Fin m := ⟨(j : ℕ), hj_lt_m⟩
        have hk12_ne : k₁ ≠ k₂ := fun h => by
          have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk12_ne.symm, Finset.mem_univ k₂⟩)]
        have hrest : (∑ k ∈ (Finset.univ.erase k₁).erase k₂, Q k j) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
          have hne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hv2 : (k : ℕ) ≠ (j : ℕ) := fun h => hne2 (Fin.ext h)
          have hv1 : (k : ℕ) ≠ (j : ℕ) - 1 := fun h => hne1 (Fin.ext h)
          dsimp [Q]; split_ifs <;> first | rfl | omega
        rw [hrest, add_zero]
        have hQk1 : Q k₁ j = ((j : ℕ) : ℝ) / (m : ℝ) := by
          dsimp [Q, k₁]
          have hne : ¬((j : ℕ) = (j : ℕ) - 1) := by omega
          have heq : (j : ℕ) = (j : ℕ) - 1 + 1 := by omega
          simp only [hne, ↓reduceIte]
          have htrue : ((j : ℕ) = (j : ℕ) - 1 + 1) = True := eq_true heq
          simp only [htrue, ↓reduceIte]
          congr 1; exact_mod_cast heq.symm
        have hQk2 : Q k₂ j = ((m - (j : ℕ) : ℕ) : ℝ) / (m : ℝ) := by
          dsimp [Q, k₂]; simp
        rw [hQk1, hQk2, ← add_div]
        have hnum : ((j : ℕ) : ℝ) + ((m - (j : ℕ) : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le (le_of_lt hj_lt_m)
        rw [hnum]
        exact div_self (ne_of_gt hmR_pos)
  have hQ_row : ∀ k : Fin m, (∑ j : Fin l, Q k j) = (l : ℝ) / (m : ℝ) := by
    intro k
    let j₁ : Fin l := k.castSucc
    let j₂ : Fin l := k.succ
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; simp [j₁, j₂] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j₂⟩)]
    have hrest : (∑ j ∈ (Finset.univ.erase j₁).erase j₂, Q k j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hv2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h => hne2 (Fin.ext (by simpa [j₂] using h))
      have hv1 : (j : ℕ) ≠ (k : ℕ) := fun h => hne1 (Fin.ext (by simpa [j₁] using h))
      dsimp [Q]; split_ifs <;> first | rfl | omega
    rw [hrest, add_zero]
    have h1 : Q k j₁ = ((m - (k : ℕ) : ℕ) : ℝ) / (m : ℝ) := by dsimp [Q, j₁]; simp
    have h2 : Q k j₂ = (((k : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ) := by
      dsimp [Q, j₂]; simp
    rw [h1, h2, ← add_div]
    congr 1
    have hnat : (m - (k : ℕ)) + ((k : ℕ) + 1) = l := by have := k.isLt; dsimp [l]; omega
    exact_mod_cast hnat
  -- Output distribution `q_k = ∑ j, Q k j * s j` and ratio `q_k = p_k * γ_k`:
  let q : Fin m → ℝ := fun k => ∑ j : Fin l, Q k j * s j
  let γ : Fin m → ℝ := fun k =>
    (geomFourSum m / (4 * (m : ℝ) * geomFourSum l)) * (4 * (m : ℝ) + 1 - 3 * (k : ℕ))
  have hq_eq : ∀ k : Fin m, q k = p k * γ k := by
    intro k
    let j₁ : Fin l := k.castSucc
    let j₂ : Fin l := k.succ
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; simp [j₁, j₂] at this
    dsimp [q]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j₂⟩)]
    have hrest : (∑ j ∈ (Finset.univ.erase j₁).erase j₂, Q k j * s j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hv2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h => hne2 (Fin.ext (by simpa [j₂] using h))
      have hv1 : (j : ℕ) ≠ (k : ℕ) := fun h => hne1 (Fin.ext (by simpa [j₁] using h))
      have hQ0 : Q k j = 0 := by dsimp [Q]; split_ifs <;> first | rfl | omega
      rw [hQ0, zero_mul]
    rw [hrest, add_zero]
    have h1 : Q k j₁ = ((m : ℝ) - (k : ℕ)) / (m : ℝ) := by
      dsimp [Q, j₁]; simp [Nat.cast_sub (le_of_lt k.isLt)]
    have h2 : Q k j₂ = ((k : ℕ) + 1) / (m : ℝ) := by
      dsimp [Q, j₂]; simp
    have hs1 : s j₁ = (4 : ℝ)⁻¹ ^ (k : ℕ) / geomFourSum l := rfl
    have hs2 : s j₂ = ((4 : ℝ)⁻¹ ^ (k : ℕ) * (4 : ℝ)⁻¹) / geomFourSum l := by
      dsimp [s, j₂]; rw [pow_succ]
    rw [h1, h2, hs1, hs2]
    dsimp [p, γ]
    field_simp [ne_of_gt hmR_pos, ne_of_gt hSl_pos, ne_of_gt hSm_pos]
    ring
  have hp_pos : ∀ k : Fin m, 0 < p k := fun k => div_pos (by positivity) hSm_pos
  have hp_anti : ∀ i j : Fin m, (i : ℕ) ≤ (j : ℕ) → p j ≤ p i := by
    intro i j hij
    dsimp [p]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (le_of_lt hSm_pos)
  -- Single-crossing property: `q i > p i` and `q j < p j` force `(i : ℕ) < (j : ℕ)` and `p j ≤ p i`!
  have hsingle_cross : ∀ i j : Fin m, p i < q i → q j < p j → p j ≤ p i := by
    intro i j hi hj
    rw [hq_eq i] at hi
    rw [hq_eq j] at hj
    have hγi : 1 < γ i := (lt_mul_iff_one_lt_right (hp_pos i)).mp hi
    have hγj : γ j < 1 := (mul_lt_iff_lt_one_right (hp_pos j)).mp hj
    have hγ_lt : γ j < γ i := lt_trans hγj hγi
    have hfac_pos : 0 < geomFourSum m / (4 * (m : ℝ) * geomFourSum l) := by positivity
    have hlin : 4 * (m : ℝ) + 1 - 3 * (j : ℕ) < 4 * (m : ℝ) + 1 - 3 * (i : ℕ) :=
      lt_of_mul_lt_mul_left hγ_lt (le_of_lt hfac_pos)
    have hij_R : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by linarith
    have hij_N : (i : ℕ) < (j : ℕ) := Nat.cast_lt.mp hij_R
    exact hp_anti i j (le_of_lt hij_N)
  -- Probability conservation `∑ q k = 1` and `∑ p k = 1`:
  have hsum_s : (∑ j : Fin l, s j) = 1 := by
    dsimp [s]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hSl_pos)
  have hsum_p : (∑ k : Fin m, p k) = 1 := by
    dsimp [p]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hSm_pos)
  have hsum_q : (∑ k : Fin m, q k) = 1 := by
    dsimp [q]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hQ_col, one_mul]
    exact hsum_s
  -- Step 2: Explicit doubly-stochastic matrix `D : Fin m → Fin m → ℝ`:
  let e : Fin m → ℝ := fun k => max (q k - p k) 0
  let f : Fin m → ℝ := fun k => max (p k - q k) 0
  have he_nn : ∀ k, 0 ≤ e k := fun k => le_max_right _ _
  have hf_nn : ∀ k, 0 ≤ f k := fun k => le_max_right _ _
  have hef_diff : ∀ k : Fin m, e k - f k = q k - p k := by
    intro k
    dsimp [e, f]
    rcases le_or_gt (p k) (q k) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_lt h)),
        max_eq_left (sub_nonneg.mpr (le_of_lt h))]; ring
  let Δ : ℝ := ∑ k : Fin m, e k
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun k _ => he_nn k
  have hsum_f : (∑ k : Fin m, f k) = Δ := by
    have h0 : (∑ k : Fin m, (e k - f k)) = 0 := by
      simp_rw [hef_diff]
      rw [Finset.sum_sub_distrib, hsum_q, hsum_p, sub_self]
    rw [Finset.sum_sub_distrib] at h0
    dsimp [Δ]; linarith
  -- Core gap inequality whenever `0 < e a` and `0 < f b`:
  have hgap : ∀ a b : Fin m, 0 < e a → 0 < f b →
      a ≠ b ∧ e a + f b ≤ q a - q b ∧ 0 < q a - q b := by
    intro a b hea hfb
    have hqa : p a < q a := by
      by_contra hnot
      have h0 : e a = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hnot))
      linarith
    have hqb : q b < p b := by
      by_contra hnot
      have h0 : f b = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hnot))
      linarith
    have hab_ne : a ≠ b := fun h => by subst h; linarith
    have hp_ba : p b ≤ p a := hsingle_cross a b hqa hqb
    have hea_eq : e a = q a - p a := max_eq_left (le_of_lt (sub_pos.mpr hqa))
    have hfb_eq : f b = p b - q b := max_eq_left (le_of_lt (sub_pos.mpr hqb))
    exact ⟨hab_ne, by linarith, by linarith⟩
  let D : Fin m → Fin m → ℝ := fun i j =>
    if Δ = 0 then (if i = j then 1 else 0)
    else
      let D_off : Fin m → Fin m → ℝ := fun a b =>
        if 0 < e a ∧ 0 < f b then (e a * f b) / (Δ * (q a - q b))
        else if 0 < f a ∧ 0 < e b then (f a * e b) / (Δ * (q b - q a))
        else 0
      if i = j then 1 - ∑ r ∈ Finset.univ.erase i, D_off i r else D_off i j
  have hD_sym : ∀ i j : Fin m, D i j = D j i := by
    intro i j
    dsimp [D]
    by_cases hΔ0 : Δ = 0
    · by_cases hij : i = j
      · subst hij; simp [hΔ0]
      · simp [hΔ0, hij, Ne.symm hij]
    · simp only [hΔ0, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rfl
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        split_ifs with h1 h2 h3 h4 h5 h6
        all_goals
          first
          | rfl
          | (rw [mul_comm (e i) (f j)]; done)
          | (rw [mul_comm (f i) (e j)]; done)
          | linarith [(hgap i j h1.1 h1.2).2.2, (hgap j i h2.1 h2.2).2.2]
          | (exfalso; tauto)
  have hD_row : ∀ i : Fin m, (∑ j : Fin m, D i j) = 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    dsimp [D]
    by_cases hΔ0 : Δ = 0
    · simp only [hΔ0, ↓reduceIte]
      have h0 : (∑ x ∈ Finset.univ.erase i, (if i = x then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.ne_of_mem_erase hx).symm]
      rw [h0, add_zero]
    · simp only [hΔ0, ↓reduceIte]
      have hcongr : (∑ x ∈ Finset.univ.erase i,
          if i = x then 1 - ∑ r ∈ Finset.univ.erase i,
            (if 0 < e i ∧ 0 < f r then e i * f r / (Δ * (q i - q r))
             else if 0 < f i ∧ 0 < e r then f i * e r / (Δ * (q r - q i))
             else 0)
          else
            (if 0 < e i ∧ 0 < f x then e i * f x / (Δ * (q i - q x))
             else if 0 < f i ∧ 0 < e x then f i * e x / (Δ * (q x - q i))
             else 0)) =
          ∑ r ∈ Finset.univ.erase i,
            (if 0 < e i ∧ 0 < f r then e i * f r / (Δ * (q i - q r))
             else if 0 < f i ∧ 0 < e r then f i * e r / (Δ * (q r - q i))
             else 0) :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.ne_of_mem_erase hx).symm]
      rw [hcongr, sub_add_cancel]
  have hD_col : ∀ j : Fin m, (∑ i : Fin m, D i j) = 1 := by
    intro j; simp_rw [hD_sym _ j]; exact hD_row j
  have hD_nn : ∀ i j : Fin m, 0 ≤ D i j := by
    intro i j
    dsimp [D]
    by_cases hΔ0 : Δ = 0
    · simp only [hΔ0, ↓reduceIte]; split_ifs <;> norm_num
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
      simp only [hΔ0, ↓reduceIte]
      let D_off : Fin m → Fin m → ℝ := fun a b =>
        if 0 < e a ∧ 0 < f b then (e a * f b) / (Δ * (q a - q b))
        else if 0 < f a ∧ 0 < e b then (f a * e b) / (Δ * (q b - q a))
        else 0
      have hDoff_nn : ∀ a b : Fin m, 0 ≤ D_off a b := by
        intro a b
        dsimp [D_off]
        split_ifs with h1 h2
        · have hg := (hgap a b h1.1 h1.2).2.2
          positivity
        · have hg := (hgap b a h2.2 h2.1).2.2
          positivity
        · exact le_refl 0
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, sub_nonneg]
        -- Bound `∑ r ∈ erase i, D_off i r ≤ 1`:
        by_cases hei : 0 < e i
        · have hfi0 : ¬(0 < f i) := by
            intro hfi
            exact (hgap i i hei hfi).1 rfl
          have hle_f : ∀ r ∈ Finset.univ.erase i, D_off i r ≤ f r / Δ := by
            intro r _
            dsimp [D_off]
            by_cases hfr : 0 < f r
            · have hg := (hgap i r hei hfr).2
              simp only [hei, hfr, and_self, ↓reduceIte]
              have hden : Δ * e i ≤ Δ * (q i - q r) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hΔ_pos)
              calc
                e i * f r / (Δ * (q i - q r))
                    ≤ e i * f r / (Δ * e i) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
                _ = f r / Δ := by
                      field_simp [ne_of_gt hei, ne_of_gt hΔ_pos]
            · simp [hfr, hfi0, div_nonneg (hf_nn r) (le_of_lt hΔ_pos)]
          calc
            (∑ r ∈ Finset.univ.erase i, D_off i r)
                ≤ ∑ r ∈ Finset.univ.erase i, f r / Δ := Finset.sum_le_sum hle_f
            _ ≤ ∑ r : Fin m, f r / Δ :=
                  Finset.sum_le_univ_sum_of_nonneg fun r => div_nonneg (hf_nn r) (le_of_lt hΔ_pos)
            _ = 1 := by rw [← Finset.sum_div, hsum_f, div_self (ne_of_gt hΔ_pos)]
        · by_cases hfi : 0 < f i
          · have hle_e : ∀ r ∈ Finset.univ.erase i, D_off i r ≤ e r / Δ := by
              intro r _
              dsimp [D_off]
              by_cases her : 0 < e r
              · have hg := (hgap r i her hfi).2
                simp only [hei, false_and, ↓reduceIte, hfi, her, and_self]
                have hden : Δ * f i ≤ Δ * (q r - q i) :=
                  mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hΔ_pos)
                calc
                  f i * e r / (Δ * (q r - q i))
                      ≤ f i * e r / (Δ * f i) :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
                  _ = e r / Δ := by
                        field_simp [ne_of_gt hfi, ne_of_gt hΔ_pos]
              · simp [hei, her, div_nonneg (he_nn r) (le_of_lt hΔ_pos)]
            calc
              (∑ r ∈ Finset.univ.erase i, D_off i r)
                  ≤ ∑ r ∈ Finset.univ.erase i, e r / Δ := Finset.sum_le_sum hle_e
              _ ≤ ∑ r : Fin m, e r / Δ :=
                    Finset.sum_le_univ_sum_of_nonneg fun r => div_nonneg (he_nn r) (le_of_lt hΔ_pos)
              _ = 1 := by rw [← Finset.sum_div, div_self (ne_of_gt hΔ_pos)]
          · have h0 : (∑ r ∈ Finset.univ.erase i, D_off i r) = 0 :=
              Finset.sum_eq_zero fun r _ => by dsimp [D_off]; simp [hei, hfi]
            rw [h0]; norm_num
      · simp only [hij, ↓reduceIte]
        exact hDoff_nn i j
  have hD_act_q : ∀ i : Fin m, (∑ j : Fin m, D i j * q j) = p i := by
    intro i
    by_cases hΔ0 : Δ = 0
    · have he0 : ∀ k : Fin m, e k = 0 :=
        fun k => (Finset.sum_eq_zero_iff_of_nonneg fun r _ => he_nn r).mp hΔ0 k (Finset.mem_univ k)
      have hf0 : ∀ k : Fin m, f k = 0 :=
        fun k => (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hf_nn r).mp
          (hsum_f.trans hΔ0) k (Finset.mem_univ k)
      have hqp : q i = p i := by
        have hd := hef_diff i
        rw [he0 i, hf0 i, sub_zero] at hd
        linarith
      rw [Finset.sum_eq_single i]
      · dsimp [D]; simp [hΔ0, hqp]
      · intro j _ hji; dsimp [D]; simp [hΔ0, hji.symm]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · have hΔ_ne : Δ ≠ 0 := hΔ0
      let D_off : Fin m → Fin m → ℝ := fun a b =>
        if 0 < e a ∧ 0 < f b then (e a * f b) / (Δ * (q a - q b))
        else if 0 < f a ∧ 0 < e b then (f a * e b) / (Δ * (q b - q a))
        else 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag_i : D i i = 1 - ∑ r ∈ Finset.univ.erase i, D_off i r := by
        dsimp [D, D_off]; simp [hΔ0]
      have hoff_i : (∑ r ∈ Finset.univ.erase i, D i r * q r) =
          ∑ r ∈ Finset.univ.erase i, D_off i r * q r :=
        Finset.sum_congr rfl fun r hr => by
          have hne : i ≠ r := (Finset.ne_of_mem_erase hr).symm
          dsimp [D, D_off]; simp [hΔ0, hne]
      rw [hdiag_i, hoff_i, sub_mul, one_mul, Finset.sum_mul]
      have hcomb : (q i - ∑ r ∈ Finset.univ.erase i, D_off i r * q i) +
          (∑ r ∈ Finset.univ.erase i, D_off i r * q r) =
          q i - ∑ r ∈ Finset.univ.erase i, D_off i r * (q i - q r) := by
        have hsub : (∑ r ∈ Finset.univ.erase i, D_off i r * (q i - q r)) =
            (∑ r ∈ Finset.univ.erase i, D_off i r * q i) -
            (∑ r ∈ Finset.univ.erase i, D_off i r * q r) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub]; ring
      rw [hcomb]
      by_cases hei : 0 < e i
      · have hfi0 : ¬(0 < f i) := fun hfi => (hgap i i hei hfi).1 rfl
        have hfi_eq0 : f i = 0 := le_antisymm (not_lt.mp hfi0) (hf_nn i)
        have hterm : ∀ r ∈ Finset.univ.erase i,
            D_off i r * (q i - q r) = e i * f r / Δ := by
          intro r _
          dsimp [D_off]
          by_cases hfr : 0 < f r
          · have hq_ne : q i - q r ≠ 0 := ne_of_gt (hgap i r hei hfr).2.2
            simp only [hei, hfr, and_self, ↓reduceIte]
            field_simp [hΔ_ne, hq_ne]
          · have hfr0 : f r = 0 := le_antisymm (not_lt.mp hfr) (hf_nn r)
            simp [hfi0, hfr0]
        rw [Finset.sum_congr rfl hterm]
        have hfull : (∑ r ∈ Finset.univ.erase i, e i * f r / Δ) = e i := by
          have h1 : (∑ r : Fin m, e i * f r / Δ) = e i := by
            rw [← Finset.sum_div, ← Finset.mul_sum, hsum_f]
            exact mul_div_cancel_right₀ (e i) hΔ_ne
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
          rw [hfi_eq0, mul_zero, zero_div, zero_add] at h1
          exact h1
        rw [hfull]
        have hd := hef_diff i
        rw [hfi_eq0, sub_zero] at hd
        linarith
      · by_cases hfi : 0 < f i
        · have hei_eq0 : e i = 0 := le_antisymm (not_lt.mp hei) (he_nn i)
          have hterm : ∀ r ∈ Finset.univ.erase i,
              D_off i r * (q i - q r) = -(f i * e r / Δ) := by
            intro r _
            dsimp [D_off]
            by_cases her : 0 < e r
            · have hq_ne : q r - q i ≠ 0 := ne_of_gt (hgap r i her hfi).2.2
              simp only [hei, false_and, ↓reduceIte, hfi, her, and_self]
              field_simp [hΔ_ne, hq_ne]
              ring
            · have her0 : e r = 0 := le_antisymm (not_lt.mp her) (he_nn r)
              simp [hei, her0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
          have hfull : (∑ r ∈ Finset.univ.erase i, f i * e r / Δ) = f i := by
            have h1 : (∑ r : Fin m, f i * e r / Δ) = f i := by
              rw [← Finset.sum_div, ← Finset.mul_sum]
              exact mul_div_cancel_right₀ (f i) hΔ_ne
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
            rw [hei_eq0, mul_zero, zero_div, zero_add] at h1
            exact h1
          rw [hfull]
          have hd := hef_diff i
          rw [hei_eq0, zero_sub] at hd
          linarith
        · have hei0 : e i = 0 := le_antisymm (not_lt.mp hei) (he_nn i)
          have hfi0 : f i = 0 := le_antisymm (not_lt.mp hfi) (hf_nn i)
          have h0 : (∑ r ∈ Finset.univ.erase i, D_off i r * (q i - q r)) = 0 :=
            Finset.sum_eq_zero fun r _ => by dsimp [D_off]; simp [hei, hfi]
          rw [h0, sub_zero]
          have hd := hef_diff i
          rw [hei0, hfi0, sub_zero] at hd
          linarith
  -- Step 3: Lift `Q` and `D` via `classicalKernelCPTP` and compose!
  let Φ_Q := classicalKernelCPTP Q hQ_nn hQ_col
  let Φ_D := classicalKernelCPTP D hD_nn hD_col
  refine ⟨Φ_D.comp Φ_Q, fun idx => ?_⟩
  rw [CPTPMap.comp_apply]
  fin_cases idx
  · change Φ_D.apply (Φ_Q.apply (geomUniformExp l 0)) = geomUniformExp m 0
    unfold geomUniformExp
    simp only [Matrix.cons_val_zero]
    rw [classicalKernelCPTP_apply_diagonal, classicalKernelCPTP_apply_diagonal]
    congr 1; ext i; congr 1
    exact hD_act_q i
  · change Φ_D.apply (Φ_Q.apply (geomUniformExp l 1)) = geomUniformExp m 1
    change Φ_D.apply (Φ_Q.apply (diagonal (fun _ : Fin l => (((1 : ℝ) / (l : ℝ) : ℝ) : ℂ)))) =
      diagonal (fun _ : Fin m => (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ))
    rw [classicalKernelCPTP_apply_diagonal, classicalKernelCPTP_apply_diagonal]
    congr 1; ext i; congr 1
    have hQ_unif : ∀ r : Fin m, (∑ j : Fin l, Q r j * ((1 : ℝ) / (l : ℝ))) = (1 : ℝ) / (m : ℝ) := by
      intro r
      rw [← Finset.sum_mul, hQ_row r]
      field_simp [ne_of_gt hlR_pos, ne_of_gt hmR_pos]
    simp_rw [hQ_unif, ← Finset.sum_mul, hD_row i, one_mul]

/-- Downward chaining of `exactConvertible_geomUniformExp_succ` from any `l ≥ a ≥ 1` to `a`! -/
lemma exactConvertible_geomUniformExp_of_le {a : ℕ} (ha : 0 < a) :
    ∀ k : ℕ, ExactConvertible (geomUniformExp (a + k)) (geomUniformExp a)
  | 0 => ExactConvertible.refl _
  | k + 1 =>
      (exactConvertible_geomUniformExp_succ (by omega : 0 < a + k)).trans
        (exactConvertible_geomUniformExp_of_le ha k)

/-- **Single-Copy Preparation of the `a`-Dimensional Commuting Catalyst (`additive spectra §7`)**:
    A single copy of `submonoidSourceExp` prepares `geomUniformExp (G.min' hG_ne)`! -/
theorem exactConvertible_source_to_min_geomUniformExp {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    ExactConvertible (submonoidSourceExp hG_ne) (geomUniformExp (G.min' hG_ne)) := by
  let a := G.min' hG_ne
  let d := submonoidDim hG_ne
  have ha_pos : 0 < a := hG_pos a (Finset.min'_mem G hG_ne)
  have ha_le_d : a ≤ d := by
    have hab : a ≤ G.max' hG_ne := Finset.min'_le G _ (Finset.max'_mem G hG_ne)
    dsimp [d, submonoidDim]; omega
  have hd_eq : d = a + (d - a) := (Nat.add_sub_of_le ha_le_d).symm
  refine (exactConvertible_source_to_geomUniformExp hG_ne).trans ?_
  change ExactConvertible (geomUniformExp d) (geomUniformExp a)
  rw [hd_eq]
  exact exactConvertible_geomUniformExp_of_le ha_pos (d - a)

/-! ## 6. Finite-Window Frequency-Matching Commuting Catalyst Upper Bound (`1 ≤ n ≤ N`, `additive spectra §4–§5`) -/

/-- General diagonal commuting catalyst experiment on `Fin m` with position profile `tPos : Fin m → ℕ`:
    row `0` has diagonal `4⁻^{tPos k} / ∑_j 4⁻^{tPos j}`, row `1` has uniform diagonal `1 / m`.
    Note: when `tPos k = k.1`, this is definitionally identical to `geomUniformExp m`! -/
def diagPosCatalyst {m : ℕ} (tPos : Fin m → ℕ) : Experiment 2 m :=
  let S_t : ℝ := ∑ j : Fin m, (4 : ℝ)⁻¹ ^ (tPos j)
  ![diagonal (fun k : Fin m => (((4 : ℝ)⁻¹ ^ (tPos k) / S_t : ℝ) : ℂ)),
    diagonal (fun _ : Fin m => (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ))]

lemma diagPosCatalyst_id_eq_geomUniformExp (m : ℕ) :
    diagPosCatalyst (fun k : Fin m => (k : ℕ)) = geomUniformExp m := rfl

lemma isFaithful_diagPosCatalyst {m : ℕ} (hm : 0 < m) (tPos : Fin m → ℕ) :
    IsFaithfulExperiment (diagPosCatalyst tPos) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let S_t : ℝ := ∑ j : Fin m, (4 : ℝ)⁻¹ ^ (tPos j)
  have hSt : 0 < S_t :=
    Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  intro l
  fin_cases l
  · change IsFaithfulState (diagPosCatalyst tPos 0)
    refine ⟨isPD_diagonal_real fun k => div_pos (by positivity) hSt, ?_⟩
    change Matrix.trace (diagonal (fun k : Fin m => (((4 : ℝ)⁻¹ ^ (tPos k) / S_t : ℝ) : ℂ))) = 1
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, ← Complex.ofReal_sum]
    norm_cast
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hSt)
  · change IsFaithfulState (diagPosCatalyst tPos 1)
    refine ⟨isPD_diagonal_real fun _ => div_pos zero_lt_one hmR, ?_⟩
    change Matrix.trace (diagonal (fun _ : Fin m => (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ))) = 1
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, ← Complex.ofReal_sum]
    norm_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hmR)

lemma diagPosCatalyst_comm {m : ℕ} (tPos : Fin m → ℕ) :
    diagPosCatalyst tPos 0 * diagPosCatalyst tPos 1 =
      diagPosCatalyst tPos 1 * diagPosCatalyst tPos 0 := by
  unfold diagPosCatalyst
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, diagonal_mul_diagonal]
  congr 1
  ext k
  ring

/-- Real row-1 uniform diagonal matrix `diag(1 / m)` of `diagPosCatalyst`. -/
def uniformDiagReal (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k l => if k = l then (1 : ℝ) / (m : ℝ) else 0

lemma uniformDiagReal_map_ofReal {m : ℕ} (tPos : Fin m → ℕ) :
    (uniformDiagReal m).map Complex.ofReal = diagPosCatalyst tPos 1 := by
  ext k l
  change Complex.ofReal (if k = l then (1 : ℝ) / (m : ℝ) else 0) =
    (diagonal (fun _ : Fin m => (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ))) k l
  by_cases h : k = l
  · subst h; simp
  · simp [h]

lemma uniformDiagReal_symm (m : ℕ) (k l : Fin m) :
    uniformDiagReal m k l = uniformDiagReal m l k := by
  unfold uniformDiagReal
  by_cases h : k = l
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Scaling profile `mK_k = √(m / S_t) · 2⁻^{tPos k}` satisfying `diag(mK) * Q * diag(mK) = row 0`. -/
def diagPosMVec {m : ℕ} (tPos : Fin m → ℕ) (k : Fin m) : ℝ :=
  let S_t : ℝ := ∑ j : Fin m, (4 : ℝ)⁻¹ ^ (tPos j)
  Real.sqrt ((m : ℝ) / S_t) / (2 : ℝ) ^ (tPos k)

lemma diagPosCatalyst_row0_eq_conj {m : ℕ} (hm : 0 < m) (tPos : Fin m → ℕ) :
    diagPosCatalyst tPos 0 =
      diagonal (fun k : Fin m => (diagPosMVec tPos k : ℂ)) *
        diagPosCatalyst tPos 1 *
        diagonal (fun k : Fin m => (diagPosMVec tPos k : ℂ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let S_t : ℝ := ∑ j : Fin m, (4 : ℝ)⁻¹ ^ (tPos j)
  have hSt : 0 < S_t :=
    Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  change diagonal (fun k : Fin m => (((4 : ℝ)⁻¹ ^ (tPos k) / S_t : ℝ) : ℂ)) =
    diagonal (fun k : Fin m => (diagPosMVec tPos k : ℂ)) *
      diagonal (fun _ : Fin m => (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) *
      diagonal (fun k : Fin m => (diagPosMVec tPos k : ℂ))
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  ext k
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  unfold diagPosMVec
  dsimp only
  change (4 : ℝ)⁻¹ ^ (tPos k) / S_t =
    (Real.sqrt ((m : ℝ) / S_t) / (2 : ℝ) ^ (tPos k)) * ((1 : ℝ) / (m : ℝ)) *
      (Real.sqrt ((m : ℝ) / S_t) / (2 : ℝ) ^ (tPos k))
  have hsq : Real.sqrt ((m : ℝ) / S_t) * Real.sqrt ((m : ℝ) / S_t) = (m : ℝ) / S_t :=
    Real.mul_self_sqrt (le_of_lt (div_pos hmR hSt))
  have h24 : (2 : ℝ) ^ (tPos k) * (2 : ℝ) ^ (tPos k) = (4 : ℝ) ^ (tPos k) := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hp_ne : (2 : ℝ) ^ (tPos k) ≠ 0 := by positivity
  rw [inv_pow]
  have h1 : (Real.sqrt ((m : ℝ) / S_t) / (2 : ℝ) ^ (tPos k)) * ((1 : ℝ) / (m : ℝ)) *
      (Real.sqrt ((m : ℝ) / S_t) / (2 : ℝ) ^ (tPos k)) =
      ((Real.sqrt ((m : ℝ) / S_t) * Real.sqrt ((m : ℝ) / S_t)) * ((1 : ℝ) / (m : ℝ))) /
        ((2 : ℝ) ^ (tPos k) * (2 : ℝ) ^ (tPos k)) := by ring
  rw [h1, hsq, h24]
  field_simp [ne_of_gt hmR, ne_of_gt hSt]

/-- Predicate for the target long edge `{1, 3}` in `submonoidBYReal`. -/
def isTargetLongPair {d : ℕ} (a b : Fin d) : Prop :=
  ((a : ℕ) = 1 ∧ (b : ℕ) = 3) ∨ ((a : ℕ) = 3 ∧ (b : ℕ) = 1)

lemma submonoidBYReal_nonzero_cases {G : Finset ℕ} (hG_ne : G.Nonempty)
    {a b : Fin (submonoidDim hG_ne)} (h : submonoidBYReal hG_ne a b ≠ 0) :
    isTargetLongPair a b ∨
      (a = b ∨ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) := by
  unfold submonoidBYReal at h
  simp only [Matrix.of_apply] at h
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · simp only [hab, ↓reduceIte] at h
    by_cases hedge : isSubmonoidYOffEdge a b = true
    · simp only [isSubmonoidYOffEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hedge
      rcases hedge with ((h1 | h2) | h3) | h4
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
      · exact Or.inl (Or.inl h3)
      · exact Or.inl (Or.inr h4)
    · simp [hedge] at h

lemma submonoidBXReal_ne_zero_of_adj_or_eq {G : Finset ℕ} (hG_ne : G.Nonempty)
    {a b : Fin (submonoidDim hG_ne)}
    (h : a = b ∨ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) :
    submonoidBXReal hG_ne a b ≠ 0 := by
  have hd_pos : 0 < submonoidDim hG_ne := by unfold submonoidDim; omega
  unfold submonoidBXReal
  simp only [Matrix.of_apply]
  rcases h with rfl | h1 | h2
  · simp only [↓reduceIte]
    positivity
  · have hne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    have hedge : isSubmonoidXOffEdge G a b = true := by simp [isSubmonoidXOffEdge, h1]
    simp only [hne, ↓reduceIte, hedge]
    exact ne_of_gt (submonoidEps_pos hG_ne)
  · have hne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    have hedge : isSubmonoidXOffEdge G a b = true := by simp [isSubmonoidXOffEdge, h2]
    simp only [hne, ↓reduceIte, hedge]
    exact ne_of_gt (submonoidEps_pos hG_ne)

lemma submonoidBXReal_ne_zero_of_mem_L {G : Finset ℕ} (hG_ne : G.Nonempty)
    {g : ℕ} (hg : g ∈ insert 0 G) (hg_lt : g + 2 < submonoidDim hG_ne) :
    submonoidBXReal hG_ne ⟨g, by omega⟩ ⟨g + 2, hg_lt⟩ ≠ 0 ∧
    submonoidBXReal hG_ne ⟨g + 2, hg_lt⟩ ⟨g, by omega⟩ ≠ 0 := by
  have heps := ne_of_gt (submonoidEps_pos hG_ne)
  constructor
  · unfold submonoidBXReal
    have hne : (⟨g, by omega⟩ : Fin (submonoidDim hG_ne)) ≠ ⟨g + 2, hg_lt⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hedge : isSubmonoidXOffEdge G (⟨g, by omega⟩ : Fin (submonoidDim hG_ne)) ⟨g + 2, hg_lt⟩ = true := by
      simp [isSubmonoidXOffEdge, hg]
    simp [hne, hedge, heps]
  · unfold submonoidBXReal
    have hne : (⟨g + 2, hg_lt⟩ : Fin (submonoidDim hG_ne)) ≠ ⟨g, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hedge : isSubmonoidXOffEdge G (⟨g + 2, hg_lt⟩ : Fin (submonoidDim hG_ne)) ⟨g, by omega⟩ = true := by
      simp [isSubmonoidXOffEdge, hg]
    simp [hne, hedge, heps]

lemma submonoidBXReal_ge_eps_of_ne_zero {G : Finset ℕ} (hG_ne : G.Nonempty)
    {a b : Fin (submonoidDim hG_ne)} (h : submonoidBXReal hG_ne a b ≠ 0) :
    submonoidEps hG_ne ≤ submonoidBXReal hG_ne a b := by
  have hd_pos : 0 < submonoidDim hG_ne := by unfold submonoidDim; omega
  have hdR_pos : (0 : ℝ) < (submonoidDim hG_ne : ℝ) := Nat.cast_pos.mpr hd_pos
  unfold submonoidBXReal at h ⊢
  simp only [Matrix.of_apply] at h ⊢
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
    unfold submonoidEps
    field_simp [ne_of_gt hdR_pos]
    linarith
  · simp only [hab, ↓reduceIte] at h ⊢
    by_cases hedge : isSubmonoidXOffEdge G a b = true
    · simp [hedge]
    · simp [hedge] at h

/-- **Frequency-Matching Supply Lemma (`additive spectra §4`, Equation (5))**:
    Given cyclic shift table `(tPos, prevJ, elem)` on `Fin m`, every active target pair
    `((u, k), (v, k))` (`∀ t, BYReal (u t) (v t) ≠ 0`) admits an active source pair
    `((x, j), (y, j))` (`∀ t, BXReal (x t) (y t) ≠ 0`) with identical total defects! -/
lemma exists_frequency_matching_supply {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n m : ℕ} (_hn : 0 < n) (_hm : 0 < m)
    (tPos : Fin m → ℕ) (prevJ : Fin m → Fin m) (elem : Fin m → Fin n → ℕ)
    (helem_L : ∀ (j : Fin m) (t : Fin n), elem j t ∈ insert 0 G)
    (hcycle : ∀ k : Fin m, tPos k + n = tPos (prevJ k) + ∑ t : Fin n, elem (prevJ k) t)
    (u v : Fin n → Fin (submonoidDim hG_ne))
    (huv_Y : ∀ t : Fin n, submonoidBYReal hG_ne (u t) (v t) ≠ 0)
    (k : Fin m) :
    ∃ (x y : Fin n → Fin (submonoidDim hG_ne)) (j : Fin m),
      (∀ t : Fin n, submonoidBXReal hG_ne (x t) (y t) ≠ 0) ∧
      (∑ t : Fin n, (x t : ℕ)) + tPos j = (∑ t : Fin n, (u t : ℕ)) + tPos k ∧
      (∑ t : Fin n, (y t : ℕ)) + tPos j = (∑ t : Fin n, (v t : ℕ)) + tPos k := by
  let a := G.min' hG_ne
  let b := G.max' hG_ne
  let d := submonoidDim hG_ne
  have ha_in_G : a ∈ G := Finset.min'_mem G hG_ne
  have ha_pos : 0 < a := hG_pos a ha_in_G
  have ha_le_b : a ≤ b := Finset.le_max' G a ha_in_G
  have hd_eq : d = b + 3 := rfl
  have hmemL_lt : ∀ g ∈ insert 0 G, g + 2 < d := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgG
    · omega
    · have hle : g ≤ b := Finset.le_max' G g hgG
      omega
  by_cases hall : ∀ t : Fin n, isTargetLongPair (u t) (v t)
  · -- Case 1: All `n` physical pairs are target long edges `(1, 3)` or `(3, 1)`:
    let j := prevJ k
    let xy : Fin n → Fin d × Fin d := fun t =>
      let gt := elem j t
      have hgt_lt : gt + 2 < d := hmemL_lt gt (helem_L j t)
      if (u t : ℕ) ≤ (v t : ℕ) then (⟨gt, by omega⟩, ⟨gt + 2, hgt_lt⟩)
      else (⟨gt + 2, hgt_lt⟩, ⟨gt, by omega⟩)
    let x : Fin n → Fin d := fun t => (xy t).1
    let y : Fin n → Fin d := fun t => (xy t).2
    have hpt : ∀ t : Fin n,
        submonoidBXReal hG_ne (x t) (y t) ≠ 0 ∧
        (x t : ℕ) + 1 = elem j t + (u t : ℕ) ∧
        (y t : ℕ) + 1 = elem j t + (v t : ℕ) := by
      intro t
      have hgt_L := helem_L j t
      have hgt_lt := hmemL_lt (elem j t) hgt_L
      have hbx_pair := submonoidBXReal_ne_zero_of_mem_L hG_ne hgt_L hgt_lt
      rcases hall t with ⟨hu1, hv3⟩ | ⟨hu3, hv1⟩
      · have hle : (u t : ℕ) ≤ (v t : ℕ) := by omega
        dsimp [x, y, xy]
        simp only [hle, ↓reduceIte]
        exact ⟨hbx_pair.1, by omega, by omega⟩
      · have hnot : ¬((u t : ℕ) ≤ (v t : ℕ)) := by omega
        dsimp [x, y, xy]
        simp only [hnot, ↓reduceIte]
        exact ⟨hbx_pair.2, by omega, by omega⟩
    refine ⟨x, y, j, fun t => (hpt t).1, ?_, ?_⟩
    · have hsum_x : (∑ t : Fin n, ((x t : ℕ) + 1)) =
          ∑ t : Fin n, (elem j t + (u t : ℕ)) :=
        Finset.sum_congr rfl fun t _ => (hpt t).2.1
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hsum_x
      have hcyc := hcycle k
      change tPos k + n = tPos j + ∑ t : Fin n, elem j t at hcyc
      omega
    · have hsum_y : (∑ t : Fin n, ((y t : ℕ) + 1)) =
          ∑ t : Fin n, (elem j t + (v t : ℕ)) :=
        Finset.sum_congr rfl fun t _ => (hpt t).2.2
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hsum_y
      have hcyc := hcycle k
      change tPos k + n = tPos j + ∑ t : Fin n, elem j t at hcyc
      omega
  · -- Case 2: At least one site `t₀` is diagonal or a short adjacent edge (`¬ isTargetLongPair`):
    obtain ⟨t₀, ht₀_not_long⟩ := not_forall.mp hall
    have ht₀_short : u t₀ = v t₀ ∨ (u t₀ : ℕ) + 1 = (v t₀ : ℕ) ∨ (v t₀ : ℕ) + 1 = (u t₀ : ℕ) :=
      (submonoidBYReal_nonzero_cases hG_ne (huv_Y t₀)).resolve_left ht₀_not_long
    let LongSet : Finset (Fin n) := Finset.univ.filter (fun t => isTargetLongPair (u t) (v t))
    have ht₀_not_mem : t₀ ∉ LongSet := fun hm => ht₀_not_long (Finset.mem_filter.mp hm).2
    let k_long : ℕ := LongSet.card
    let c₀ : ℕ := min (u t₀ : ℕ) (v t₀ : ℕ)
    let δ₀ : ℕ := max (u t₀ : ℕ) (v t₀ : ℕ) - c₀
    have hδ₀_le : δ₀ ≤ 1 := by
      dsimp [δ₀, c₀]
      rcases ht₀_short with heq | h1 | h2
      · rw [heq]; omega
      · omega
      · omega
    have hc₀_bound : c₀ + δ₀ ≤ b + 2 := by
      have hu_lt := (u t₀).isLt
      have hv_lt := (v t₀).isLt
      dsimp [c₀, δ₀]
      omega
    -- Choose `(h', c')` such that `h' ≤ k_long`, `c' + δ₀ ≤ b + 2`, and `c' + h' * a = c₀ + k_long`:
    let q := k_long / a
    let r := k_long % a
    have hdiv_mod : a * q + r = k_long := Nat.div_add_mod k_long a
    have hr_lt_a : r < a := Nat.mod_lt k_long ha_pos
    have hqa_ge_q : q ≤ a * q := Nat.le_mul_of_pos_left q ha_pos
    have hchoice : ∃ (h' c' : ℕ),
        h' ≤ k_long ∧ c' + δ₀ < d ∧ c' + h' * a = c₀ + k_long := by
      by_cases hfit : c₀ + r + δ₀ ≤ b + 2
      · refine ⟨q, c₀ + r, by omega, by omega, ?_⟩
        rw [mul_comm q a]; omega
      · have hr_pos : 1 ≤ r := by omega
        have hq1_le : q + 1 ≤ k_long := by omega
        have hc_ge_a : a ≤ c₀ + r := by omega
        refine ⟨q + 1, c₀ + r - a, hq1_le, by omega, ?_⟩
        calc
          (c₀ + r - a) + (q + 1) * a
              = (c₀ + r - a) + a + a * q := by ring
          _ = c₀ + (a * q + r) := by omega
          _ = c₀ + k_long := by rw [hdiv_mod]
    obtain ⟨h', c', hh'_le, hc'_lt_d, hbalance⟩ := hchoice
    obtain ⟨A_sub, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hh'_le
    let xy : Fin n → Fin d × Fin d := fun t =>
      if t = t₀ then
        if (u t₀ : ℕ) ≤ (v t₀ : ℕ) then (⟨c', by omega⟩, ⟨c' + δ₀, hc'_lt_d⟩)
        else (⟨c' + δ₀, hc'_lt_d⟩, ⟨c', by omega⟩)
      else if t ∈ LongSet then
        let bt := if t ∈ A_sub then a else 0
        have hbt_L : bt ∈ insert 0 G := by
          dsimp [bt]; split_ifs
          · exact Finset.mem_insert_of_mem ha_in_G
          · exact Finset.mem_insert_self 0 G
        have hbt_lt : bt + 2 < d := hmemL_lt bt hbt_L
        if (u t : ℕ) ≤ (v t : ℕ) then (⟨bt, by omega⟩, ⟨bt + 2, hbt_lt⟩)
        else (⟨bt + 2, hbt_lt⟩, ⟨bt, by omega⟩)
      else (u t, v t)
    let x : Fin n → Fin d := fun t => (xy t).1
    let y : Fin n → Fin d := fun t => (xy t).2
    -- Pointwise `BXReal ≠ 0` and coordinate shift equations:
    have hBX_all : ∀ t : Fin n, submonoidBXReal hG_ne (x t) (y t) ≠ 0 := by
      intro t
      by_cases htt₀ : t = t₀
      · subst htt₀
        apply submonoidBXReal_ne_zero_of_adj_or_eq hG_ne
        dsimp [x, y, xy]
        simp only [↓reduceIte]
        by_cases hle : (u t : ℕ) ≤ (v t : ℕ)
        · simp only [hle, ↓reduceIte]
          rcases (by omega : δ₀ = 0 ∨ δ₀ = 1) with h0 | h1
          · left; apply Fin.ext; dsimp; omega
          · right; left; omega
        · simp only [hle, ↓reduceIte]
          rcases (by omega : δ₀ = 0 ∨ δ₀ = 1) with h0 | h1
          · left; apply Fin.ext; dsimp; omega
          · right; right; omega
      · by_cases htL : t ∈ LongSet
        · let bt := if t ∈ A_sub then a else 0
          have hbt_L : bt ∈ insert 0 G := by
            dsimp [bt]; split_ifs
            · exact Finset.mem_insert_of_mem ha_in_G
            · exact Finset.mem_insert_self 0 G
          have hbt_lt : bt + 2 < d := hmemL_lt bt hbt_L
          have hpair := submonoidBXReal_ne_zero_of_mem_L hG_ne hbt_L hbt_lt
          dsimp [x, y, xy]
          simp only [htt₀, ↓reduceIte, htL]
          by_cases hle : (u t : ℕ) ≤ (v t : ℕ)
          · simp only [hle, ↓reduceIte]; exact hpair.1
          · simp only [hle, ↓reduceIte]; exact hpair.2
        · dsimp [x, y, xy]
          simp only [htt₀, ↓reduceIte, htL]
          have hnotL : ¬ isTargetLongPair (u t) (v t) :=
            fun h => htL (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
          exact submonoidBXReal_ne_zero_of_adj_or_eq hG_ne
            ((submonoidBYReal_nonzero_cases hG_ne (huv_Y t)).resolve_left hnotL)
    -- Pointwise unified shift formula:
    -- Let `oldBase t := if t = t₀ then c₀ else if t ∈ LongSet then 1 else 0`
    -- and `newBase t := if t = t₀ then c' else if t ∈ LongSet then (if t ∈ A_sub then a else 0) else 0`.
    let oldBase : Fin n → ℕ := fun t => if t = t₀ then c₀ else if t ∈ LongSet then 1 else 0
    let newBase : Fin n → ℕ := fun t =>
      if t = t₀ then c' else if t ∈ LongSet then (if t ∈ A_sub then a else 0) else 0
    have hshift_xy : ∀ t : Fin n,
        (x t : ℕ) + oldBase t = (u t : ℕ) + newBase t ∧
        (y t : ℕ) + oldBase t = (v t : ℕ) + newBase t := by
      intro t
      by_cases htt₀ : t = t₀
      · subst htt₀
        dsimp [x, y, xy, oldBase, newBase, c₀, δ₀]
        simp only [↓reduceIte]
        by_cases hle : (u t : ℕ) ≤ (v t : ℕ)
        · simp only [hle, ↓reduceIte]; omega
        · simp only [hle, ↓reduceIte]; omega
      · by_cases htL : t ∈ LongSet
        · have hlong : isTargetLongPair (u t) (v t) := (Finset.mem_filter.mp htL).2
          dsimp [x, y, xy, oldBase, newBase]
          simp only [htt₀, ↓reduceIte, htL]
          rcases hlong with ⟨hu1, hv3⟩ | ⟨hu3, hv1⟩
          · have hle : (u t : ℕ) ≤ (v t : ℕ) := by omega
            simp only [hle, ↓reduceIte]; omega
          · have hnot : ¬((u t : ℕ) ≤ (v t : ℕ)) := by omega
            simp only [hnot, ↓reduceIte]; omega
        · dsimp [x, y, xy, oldBase, newBase]
          simp [htt₀, htL]
    have hsum_old : (∑ t : Fin n, oldBase t) = c₀ + k_long := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
      have h0 : oldBase t₀ = c₀ := by simp [oldBase]
      have hrest : (∑ t ∈ Finset.univ.erase t₀, oldBase t) =
          ∑ t ∈ Finset.univ.erase t₀, (if t ∈ LongSet then 1 else 0) :=
        Finset.sum_congr rfl fun t ht => by simp [oldBase, Finset.ne_of_mem_erase ht]
      have hL_sub : LongSet ⊆ Finset.univ.erase t₀ := fun t ht =>
        Finset.mem_erase.mpr ⟨fun he => ht₀_not_mem (he ▸ ht), Finset.mem_univ t⟩
      rw [h0, hrest, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hL_sub]
      simp [k_long]
    have hsum_new : (∑ t : Fin n, newBase t) = c' + h' * a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
      have h0 : newBase t₀ = c' := by simp [newBase]
      have hA_sub_erase : A_sub ⊆ Finset.univ.erase t₀ := fun t ht =>
        Finset.mem_erase.mpr ⟨fun he => ht₀_not_mem (he ▸ hA_sub ht), Finset.mem_univ t⟩
      have hrest : (∑ t ∈ Finset.univ.erase t₀, newBase t) =
          ∑ t ∈ Finset.univ.erase t₀, (if t ∈ A_sub then a else 0) :=
        Finset.sum_congr rfl fun t ht => by
          have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
          dsimp [newBase]
          by_cases htA : t ∈ A_sub
          · have htL : t ∈ LongSet := hA_sub htA
            simp [hne, htL, htA]
          · by_cases htL : t ∈ LongSet <;> simp [hne, htL, htA]
      rw [h0, hrest, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA_sub_erase,
        Finset.sum_const, smul_eq_mul, hA_card]
    refine ⟨x, y, k, hBX_all, ?_, ?_⟩
    · have hsum_x : (∑ t : Fin n, ((x t : ℕ) + oldBase t)) =
          ∑ t : Fin n, ((u t : ℕ) + newBase t) :=
        Finset.sum_congr rfl fun t _ => (hshift_xy t).1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_old, hsum_new, hbalance] at hsum_x
      omega
    · have hsum_y : (∑ t : Fin n, ((y t : ℕ) + oldBase t)) =
          ∑ t : Fin n, ((v t : ℕ) + newBase t) :=
        Finset.sum_congr rfl fun t _ => (hshift_xy t).2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_old, hsum_new, hbalance] at hsum_y
      omega

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs (le_trans hfa hfga)

/-- **Finite-Window Commuting Catalyst Channel Theorem (`1 ≤ n ≤ N`, `additive spectra §5`)**:
    For any `1 ≤ n ≤ N` and any cyclic shift table `(tPos, prevJ, elem)` of size `1 ≤ m ≤ a`,
    `intertwining_choi_cptp_of_pointwise_supply` constructs an explicit finite-Kraus `CPTPMap`
    achieving `CatalyticConvertibleWith (expTensorPow X_S n) (expTensorPow Y_S n) (diagPosCatalyst tPos)`! -/
theorem catalyticConvertibleWith_diagPosCatalyst_of_cycle {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n m : ℕ} (hn : 0 < n) (hn_le_N : n ≤ submonoidWindow hG_ne)
    (hm : 0 < m) (hm_le_a : m ≤ G.min' hG_ne)
    (tPos : Fin m → ℕ) (prevJ : Fin m → Fin m) (elem : Fin m → Fin n → ℕ)
    (helem_L : ∀ (j : Fin m) (t : Fin n), elem j t ∈ insert 0 G)
    (hcycle : ∀ k : Fin m, tPos k + n = tPos (prevJ k) + ∑ t : Fin n, elem (prevJ k) t) :
    CatalyticConvertibleWith
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) n)
      (diagPosCatalyst tPos) := by
  let a := G.min' hG_ne
  let d := submonoidDim hG_ne
  let N := submonoidWindow hG_ne
  have hd_ge4 : 4 ≤ d := submonoidDim_ge_four hG_ne hG_pos
  have hd_pos : 0 < d := by omega
  have ha_pos : 0 < a := hG_pos a (Finset.min'_mem G hG_ne)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdR_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge4
  let D_star := d ^ n * m
  -- Total defect grading `w : Fin (d ^ n * m) → ℕ`:
  let w : Fin D_star → ℕ := fun p =>
    let uk := finProdFinEquiv.symm p
    (∑ t : Fin n, ((tupleFinEquiv d n).symm uk.1 t : ℕ)) + tPos uk.2
  -- Composite `M` diagonal profile `mVecTot : Fin (d ^ n * m) → ℝ`:
  let mPow : Fin (d ^ n) → ℝ := fun u =>
    ∏ t : Fin n, submonoidMVec hG_ne ((tupleFinEquiv d n).symm u t)
  let mVecTot : Fin D_star → ℝ := fun p =>
    let uk := finProdFinEquiv.symm p
    mPow uk.1 * diagPosMVec tPos uk.2
  have hw_m : ∀ p q : Fin D_star, w p = w q → mVecTot p = mVecTot q := by
    intro p q hwpq
    let c1 : ℝ := (Real.sqrt (submonoidCSq hG_ne)) ^ n
    let S_t : ℝ := ∑ j : Fin m, (4 : ℝ)⁻¹ ^ (tPos j)
    let c2 : ℝ := Real.sqrt ((m : ℝ) / S_t)
    have hform : ∀ z : Fin D_star, mVecTot z = (c1 * c2) / (2 : ℝ) ^ (w z) := by
      intro z
      dsimp [mVecTot, mPow, w, c1, c2, S_t]
      unfold submonoidMVec diagPosMVec
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, div_mul_div_comm, ← pow_add]
    rw [hform p, hform q, hwpq]
  let R : Matrix (Fin D_star) (Fin D_star) ℝ :=
    matTensorReal (matTensorPowReal (submonoidBXReal hG_ne) n) (uniformDiagReal m)
  let Z : Matrix (Fin D_star) (Fin D_star) ℝ :=
    matTensorReal (matTensorPowReal (submonoidBYReal hG_ne) n) (uniformDiagReal m)
  have hR_sym : ∀ i j, R i j = R j i :=
    matTensorReal_symm (matTensorPowReal_symm (submonoidBXReal_symm hG_ne) n) (uniformDiagReal_symm m)
  have hZ_sym : ∀ u v, Z u v = Z v u :=
    matTensorReal_symm (matTensorPowReal_symm (submonoidBYReal_symm hG_ne) n) (uniformDiagReal_symm m)
  -- Constant diagonals `(1 / d) ^ n * (1 / m)` on both `R` and `Z`:
  let cDiag : ℝ := (1 / (d : ℝ)) ^ n * ((1 : ℝ) / (m : ℝ))
  have hR_diag : ∀ b_idx : Fin D_star, R b_idx b_idx = cDiag := by
    intro b_idx
    obtain ⟨⟨u_p, k_c⟩, rfl⟩ := finProdFinEquiv.surjective b_idx
    obtain ⟨x, rfl⟩ := (tupleFinEquiv d n).surjective u_p
    dsimp only [R, cDiag]
    rw [matTensorReal_apply, Equiv.symm_apply_apply, matTensorPowReal_tuple_apply]
    have h1 : (∏ t : Fin n, submonoidBXReal hG_ne (x t) (x t)) = (1 / (d : ℝ)) ^ n := by
      have hpt : ∀ t : Fin n, submonoidBXReal hG_ne (x t) (x t) = 1 / (d : ℝ) :=
        fun t => by simp [submonoidBXReal, d]
      simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : uniformDiagReal m k_c k_c = (1 : ℝ) / (m : ℝ) := by simp [uniformDiagReal]
    rw [h1, h2]
  have hZ_diag : ∀ a_idx : Fin D_star, Z a_idx a_idx = cDiag := by
    intro a_idx
    obtain ⟨⟨u_p, k_c⟩, rfl⟩ := finProdFinEquiv.surjective a_idx
    obtain ⟨x, rfl⟩ := (tupleFinEquiv d n).surjective u_p
    dsimp only [Z, cDiag]
    rw [matTensorReal_apply, Equiv.symm_apply_apply, matTensorPowReal_tuple_apply]
    have h1 : (∏ t : Fin n, submonoidBYReal hG_ne (x t) (x t)) = (1 / (d : ℝ)) ^ n := by
      have hpt : ∀ t : Fin n, submonoidBYReal hG_ne (x t) (x t) = 1 / (d : ℝ) :=
        fun t => by simp [submonoidBYReal, d]
      simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : uniformDiagReal m k_c k_c = (1 : ℝ) / (m : ℝ) := by simp [uniformDiagReal]
    rw [h1, h2]
  have hdiag : ∀ a_idx : Fin D_star,
      (∑ b_idx : Fin D_star, choiBaseDiag w a_idx b_idx * R b_idx b_idx) = Z a_idx a_idx := by
    intro a_idx
    simp_rw [hR_diag, hZ_diag]
    exact sum_choiBaseDiag_const_diag w cDiag a_idx
  -- Build supply function `sup : Fin D_star → Fin D_star → Fin D_star × Fin D_star` via `Classical.choose`:
  have hsup_exists : ∀ (p q : Fin D_star), p < q → Z p q ≠ 0 →
      ∃ ij : Fin D_star × Fin D_star,
        (w ij.1 = w p ∧ w ij.2 = w q) ∧
        R ij.1 ij.2 ≠ 0 ∧
        |Z p q / R ij.1 ij.2| ≤ 1 / (2 * (D_star : ℝ) ^ 2) := by
    intro p q hpq_lt hZ_nz
    have hpq_ne : p ≠ q := ne_of_lt hpq_lt
    obtain ⟨⟨u_p, k₁⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨v_p, k₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    obtain ⟨u, rfl⟩ := (tupleFinEquiv d n).surjective u_p
    obtain ⟨v, rfl⟩ := (tupleFinEquiv d n).surjective v_p
    have hZ_val : Z (finProdFinEquiv (tupleFinEquiv d n u, k₁))
        (finProdFinEquiv (tupleFinEquiv d n v, k₂)) =
        (∏ t : Fin n, submonoidBYReal hG_ne (u t) (v t)) * uniformDiagReal m k₁ k₂ := by
      dsimp only [Z]
      rw [matTensorReal_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        matTensorPowReal_tuple_apply]
    rw [hZ_val] at hZ_nz
    have hk_eq : k₁ = k₂ := by
      by_contra hkne
      have h0 : uniformDiagReal m k₁ k₂ = 0 := by simp [uniformDiagReal, hkne]
      exact hZ_nz (by rw [h0, mul_zero])
    subst hk_eq
    have huv_Y : ∀ t : Fin n, submonoidBYReal hG_ne (u t) (v t) ≠ 0 := by
      intro t h0
      have hprod_nz : (∏ s : Fin n, submonoidBYReal hG_ne (u s) (v s)) ≠ 0 :=
        fun hp0 => hZ_nz (by rw [hp0, zero_mul])
      exact (Finset.prod_ne_zero_iff.mp hprod_nz) t (Finset.mem_univ t) h0
    obtain ⟨x, y, j, hBX_all, hw1, hw2⟩ :=
      exists_frequency_matching_supply hG_ne hG_pos hn hm tPos prevJ elem helem_L hcycle u v huv_Y k₁
    let i_idx : Fin D_star := finProdFinEquiv (tupleFinEquiv d n x, j)
    let j_idx : Fin D_star := finProdFinEquiv (tupleFinEquiv d n y, j)
    have hR_val : R i_idx j_idx =
        (∏ t : Fin n, submonoidBXReal hG_ne (x t) (y t)) * ((1 : ℝ) / (m : ℝ)) := by
      dsimp only [R, i_idx, j_idx]
      rw [matTensorReal_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        matTensorPowReal_tuple_apply]
      simp [uniformDiagReal]
    refine ⟨(i_idx, j_idx), ?_, ?_, ?_⟩
    · dsimp [w, i_idx, j_idx]
      simp only [Equiv.symm_apply_apply]
      exact ⟨hw1, hw2⟩
    · rw [hR_val]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ => hBX_all t) (by positivity)
    · -- Quantitative perturbation bound `|Z / R| ≤ (δ / m) / (ε^N / m) ≤ 1 / (2 D_*²)`:
      have heps_pos : 0 < submonoidEps hG_ne := submonoidEps_pos hG_ne
      have heps_le_one : submonoidEps hG_ne ≤ 1 := by
        unfold submonoidEps
        have : (1 : ℝ) ≤ 8 * (d : ℝ) := by linarith
        exact div_le_one_of_le₀ this (by positivity)
      have hprod_X_ge : (submonoidEps hG_ne) ^ n ≤
          ∏ t : Fin n, submonoidBXReal hG_ne (x t) (y t) := by
        calc
          (submonoidEps hG_ne) ^ n
              = ∏ _ : Fin n, submonoidEps hG_ne := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ t : Fin n, submonoidBXReal hG_ne (x t) (y t) :=
                finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => le_of_lt heps_pos)
                  (fun t _ => submonoidBXReal_ge_eps_of_ne_zero hG_ne (hBX_all t))
      have hepsN_le_n : (submonoidEps hG_ne) ^ N ≤ (submonoidEps hG_ne) ^ n :=
        pow_le_pow_of_le_one (le_of_lt heps_pos) heps_le_one hn_le_N
      have hR_ge : (submonoidEps hG_ne) ^ N / (m : ℝ) ≤ R i_idx j_idx := by
        rw [hR_val, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (le_trans hepsN_le_n hprod_X_ge) (by positivity)
      have hR_pos : 0 < R i_idx j_idx :=
        lt_of_lt_of_le (div_pos (pow_pos heps_pos N) hmR_pos) hR_ge
      -- Upper bound `0 ≤ Z ≤ δ / m`: since `p ≠ q` and `k₁ = k₁`, `u ≠ v` so `∃ t₁, u t₁ ≠ v t₁`!
      have huv_ne : u ≠ v := by
        intro huv_eq
        apply hpq_ne
        rw [huv_eq]
      obtain ⟨t₁, ht₁_ne⟩ := Function.ne_iff.mp huv_ne
      have hBY_nn : ∀ t : Fin n, 0 ≤ submonoidBYReal hG_ne (u t) (v t) := by
        intro t
        unfold submonoidBYReal
        simp only [Matrix.of_apply]
        have hdel := le_of_lt (submonoidDelta_pos hG_ne hG_pos)
        split_ifs <;> positivity
      have hBY_le_one : ∀ t : Fin n, submonoidBYReal hG_ne (u t) (v t) ≤ 1 := by
        intro t
        unfold submonoidBYReal
        simp only [Matrix.of_apply]
        have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hdel1 : submonoidDelta hG_ne ≤ 1 :=
          le_trans (le_of_lt (submonoidDelta_lt_eps hG_ne hG_pos)) heps_le_one
        split_ifs <;> linarith
      have hBY_t₁ : submonoidBYReal hG_ne (u t₁) (v t₁) ≤ submonoidDelta hG_ne := by
        unfold submonoidBYReal
        simp only [Matrix.of_apply, ht₁_ne, ↓reduceIte]
        have hdel := le_of_lt (submonoidDelta_pos hG_ne hG_pos)
        split_ifs <;> linarith
      have hprod_Y_le : (∏ t : Fin n, submonoidBYReal hG_ne (u t) (v t)) ≤
          submonoidDelta hG_ne := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁)]
        have herase_le : (∏ t ∈ Finset.univ.erase t₁, submonoidBYReal hG_ne (u t) (v t)) ≤ 1 := by
          calc
            (∏ t ∈ Finset.univ.erase t₁, submonoidBYReal hG_ne (u t) (v t))
                ≤ ∏ _ ∈ Finset.univ.erase t₁, (1 : ℝ) :=
                  finset_prod_le_prod_real (Finset.univ.erase t₁) _ _
                    (fun t _ => hBY_nn t) (fun t _ => hBY_le_one t)
            _ = 1 := Finset.prod_const_one
        calc
          submonoidBYReal hG_ne (u t₁) (v t₁) *
              (∏ t ∈ Finset.univ.erase t₁, submonoidBYReal hG_ne (u t) (v t))
              ≤ submonoidDelta hG_ne * 1 :=
                mul_le_mul hBY_t₁ herase_le
                  (Finset.prod_nonneg fun t _ => hBY_nn t)
                  (le_of_lt (submonoidDelta_pos hG_ne hG_pos))
          _ = submonoidDelta hG_ne := mul_one _
      have hZ_eq' : Z (finProdFinEquiv (tupleFinEquiv d n u, k₁))
          (finProdFinEquiv (tupleFinEquiv d n v, k₁)) =
          (∏ t : Fin n, submonoidBYReal hG_ne (u t) (v t)) * ((1 : ℝ) / (m : ℝ)) := by
        rw [hZ_val]; simp [uniformDiagReal]
      have hZ_nn : 0 ≤ Z (finProdFinEquiv (tupleFinEquiv d n u, k₁))
          (finProdFinEquiv (tupleFinEquiv d n v, k₁)) := by
        rw [hZ_eq']
        exact mul_nonneg (Finset.prod_nonneg fun t _ => hBY_nn t) (by positivity)
      have hZ_le : Z (finProdFinEquiv (tupleFinEquiv d n u, k₁))
          (finProdFinEquiv (tupleFinEquiv d n v, k₁)) ≤
          submonoidDelta hG_ne / (m : ℝ) := by
        rw [hZ_eq', div_eq_mul_one_div (submonoidDelta hG_ne) (m : ℝ)]
        exact mul_le_mul_of_nonneg_right hprod_Y_le (by positivity)
      rw [abs_of_nonneg (div_nonneg hZ_nn (le_of_lt hR_pos))]
      have hDstar_le : (D_star : ℝ) ≤ (a : ℝ) * (d : ℝ) ^ N := by
        have hnat : d ^ n * m ≤ a * d ^ N := by
          rw [mul_comm (d ^ n) m]
          exact Nat.mul_le_mul hm_le_a (Nat.pow_le_pow_right hd_pos hn_le_N)
        exact_mod_cast hnat
      have hDstar_pos : (0 : ℝ) < (D_star : ℝ) := by
        have : 0 < d ^ n * m := Nat.mul_pos (Nat.pow_pos hd_pos) hm
        exact Nat.cast_pos.mpr this
      have hDstar_sq : 2 * (D_star : ℝ) ^ 2 ≤ 2 * ((a : ℝ) * (d : ℝ) ^ N) ^ 2 := by
        nlinarith
      calc
        Z (finProdFinEquiv (tupleFinEquiv d n u, k₁))
            (finProdFinEquiv (tupleFinEquiv d n v, k₁)) / R i_idx j_idx
            ≤ (submonoidDelta hG_ne / (m : ℝ)) / ((submonoidEps hG_ne) ^ N / (m : ℝ)) :=
              div_le_div₀ (div_nonneg (le_of_lt (submonoidDelta_pos hG_ne hG_pos)) (le_of_lt hmR_pos))
                hZ_le (div_pos (pow_pos heps_pos N) hmR_pos) hR_ge
        _ = submonoidDelta hG_ne / (submonoidEps hG_ne) ^ N := by
              field_simp [ne_of_gt hmR_pos, ne_of_gt (pow_pos heps_pos N)]
        _ = 1 / (2 * ((a : ℝ) * (d : ℝ) ^ N) ^ 2) := by
              unfold submonoidDelta
              dsimp only
              change ((submonoidEps hG_ne) ^ N / (2 * ((a : ℝ) * (d : ℝ) ^ N) ^ 2)) /
                  (submonoidEps hG_ne) ^ N = _
              field_simp [ne_of_gt (pow_pos heps_pos N)]
        _ ≤ 1 / (2 * (D_star : ℝ) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) hDstar_sq
  let sup : Fin D_star → Fin D_star → Fin D_star × Fin D_star := fun p q =>
    if h : p < q ∧ Z p q ≠ 0 then Classical.choose (hsup_exists p q h.1 h.2)
    else (p, q)
  have hsup_spec : ∀ p q : Fin D_star, p < q → Z p q ≠ 0 →
      (w (sup p q).1 = w p ∧ w (sup p q).2 = w q) ∧
      R (sup p q).1 (sup p q).2 ≠ 0 ∧
      |Z p q / R (sup p q).1 (sup p q).2| ≤ 1 / (2 * (D_star : ℝ) ^ 2) := by
    intro p q hl hz
    have hc : p < q ∧ Z p q ≠ 0 := ⟨hl, hz⟩
    dsimp [sup]
    simp only [hc]
    exact Classical.choose_spec (hsup_exists p q hl hz)
  obtain ⟨Φ, hΦ1, hΦ0⟩ := intertwining_choi_cptp_of_pointwise_supply w mVecTot hw_m R Z
    hR_sym hZ_sym hdiag sup
    (fun p q hl hz => (hsup_spec p q hl hz).1)
    (fun p q hl hz => (hsup_spec p q hl hz).2.1)
    (fun p q hl hz => (hsup_spec p q hl hz).2.2)
  refine ⟨Φ, fun l => ?_⟩
  have hM_eq : diagonal (fun p : Fin D_star => (mVecTot p : ℂ)) =
      matTensorPow (submonoidMOp hG_ne) n ⊗ₘ
        diagonal (fun k : Fin m => (diagPosMVec tPos k : ℂ)) := by
    dsimp [mVecTot, submonoidMOp]
    rw [diagonal_matTensor_diagonal_real mPow (diagPosMVec tPos),
      matTensorPow_diagonal_real (submonoidMVec hG_ne) n]
  have hR_C : R.map Complex.ofReal =
      expTensorPow (submonoidSourceExp hG_ne) n 1 ⊗ₘ diagPosCatalyst tPos 1 := by
    dsimp [R, expTensorPow, submonoidSourceExp]
    rw [matTensorReal_map_ofReal, matTensorPowReal_map_ofReal, uniformDiagReal_map_ofReal]
  have hZ_C : Z.map Complex.ofReal =
      expTensorPow (submonoidTargetExp hG_ne) n 1 ⊗ₘ diagPosCatalyst tPos 1 := by
    dsimp [Z, expTensorPow, submonoidTargetExp]
    rw [matTensorReal_map_ofReal, matTensorPowReal_map_ofReal, uniformDiagReal_map_ofReal]
  have hX0_pow : matTensorPow (submonoidMOp hG_ne) n *
      expTensorPow (submonoidSourceExp hG_ne) n 1 * matTensorPow (submonoidMOp hG_ne) n =
      expTensorPow (submonoidSourceExp hG_ne) n 0 := by
    dsimp [expTensorPow]
    rw [matTensorPow_mul, matTensorPow_mul, ← submonoidSourceExp_row0_eq_conj hG_ne]
  have hY0_pow : matTensorPow (submonoidMOp hG_ne) n *
      expTensorPow (submonoidTargetExp hG_ne) n 1 * matTensorPow (submonoidMOp hG_ne) n =
      expTensorPow (submonoidTargetExp hG_ne) n 0 := by
    dsimp [expTensorPow]
    rw [matTensorPow_mul, matTensorPow_mul, ← submonoidTargetExp_row0_eq_conj hG_ne]
  fin_cases l
  · change Φ.apply (expTensorPow (submonoidSourceExp hG_ne) n 0 ⊗ₘ diagPosCatalyst tPos 0) =
      expTensorPow (submonoidTargetExp hG_ne) n 0 ⊗ₘ diagPosCatalyst tPos 0
    rw [hM_eq, hR_C, hZ_C, matTensor_mul, matTensor_mul, matTensor_mul, matTensor_mul,
      hX0_pow, hY0_pow, ← diagPosCatalyst_row0_eq_conj hm tPos] at hΦ0
    exact hΦ0
  · change Φ.apply (expTensorPow (submonoidSourceExp hG_ne) n 1 ⊗ₘ diagPosCatalyst tPos 1) =
      expTensorPow (submonoidTargetExp hG_ne) n 1 ⊗ₘ diagPosCatalyst tPos 1
    rwa [hR_C, hZ_C] at hΦ1

/-- Helper: sum of `l.get` over `Fin l.length` equals `l.sum`. -/
lemma sum_fin_list_get (l : List ℕ) : (∑ i : Fin l.length, l.get i) = l.sum := by
  induction l with
  | nil => simp
  | cons hd tl => simp [Fin.sum_univ_succ]

/-- Helper: any list of positive integers has `l.length ≤ l.sum`. -/
lemma list_length_le_sum_of_pos : ∀ {l : List ℕ}, (∀ g ∈ l, 0 < g) → l.length ≤ l.sum
  | [], _ => by simp
  | g :: tl, h => by
      rw [List.length_cons, List.sum_cons]
      have hg : 1 ≤ g := h g List.mem_cons_self
      have htl : tl.length ≤ tl.sum :=
        list_length_le_sum_of_pos fun y hy => h y (List.mem_cons_of_mem g hy)
      omega

/-- **Existence of a Cyclic Shift Table of Size `m = minCatDim S n` for Every `n ≥ 1` (`additive spectra §4`)**:
    Constructs `(tPos, prevJ, elem)` in pure `ℕ` using `T(r) = (m - r) * n + ∑_{i < r} s_i`! -/
lemma exists_minCatDim_cycle_table {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n : ℕ} (_hn : 0 < n) :
    let S := AddSubmonoid.closure (G : Set ℕ)
    let m := minCatDim S n
    0 < m ∧ m ≤ G.min' hG_ne ∧
    ∃ (tPos : Fin m → ℕ) (prevJ : Fin m → Fin m) (elem : Fin m → Fin n → ℕ),
      (∀ (j : Fin m) (t : Fin n), elem j t ∈ insert 0 G) ∧
      (∀ k : Fin m, tPos k + n = tPos (prevJ k) + ∑ t : Fin n, elem (prevJ k) t) := by
  intro S m
  let a := G.min' hG_ne
  have ha_in_G : a ∈ G := Finset.min'_mem G hG_ne
  have ha_pos : 0 < a := hG_pos a ha_in_G
  have ha_in_S : a ∈ S := AddSubmonoid.subset_closure (Finset.mem_coe.mpr ha_in_G)
  have hS_pos : ∃ x ∈ S, 0 < x := ⟨a, ha_in_S, ha_pos⟩
  have hm_pos : 0 < m := minCatDim_pos hS_pos n
  have hm_le_a : m ≤ a := by
    have han : a * n ∈ S := by
      have h1 : n • a ∈ S := nsmul_mem ha_in_S n
      rwa [smul_eq_mul, mul_comm] at h1
    exact minCatDim_le_of_mul_mem ha_pos han
  have hmn_mem : m * n ∈ S := minCatDim_mul_mem hS_pos n
  obtain ⟨l₀, hl₀_G, hl₀_sum⟩ := mem_closure_finset_iff_exists_list.mp hmn_mem
  have hl₀_len : l₀.length ≤ m * n := by
    rw [← hl₀_sum]
    exact list_length_le_sum_of_pos fun g hg => hG_pos g (hl₀_G g hg)
  let l : List ℕ := l₀ ++ List.replicate (m * n - l₀.length) 0
  have hl_len : l.length = m * n := by
    dsimp [l]; rw [List.length_append, List.length_replicate]; omega
  have hl_L : ∀ x ∈ l, x ∈ insert 0 G := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact Finset.mem_insert_of_mem (hl₀_G x h1)
    · rw [List.eq_of_mem_replicate h2]; exact Finset.mem_insert_self 0 G
  have hl_sum : l.sum = m * n := by
    dsimp [l]; rw [List.sum_append, List.sum_replicate, smul_zero, add_zero, hl₀_sum]
  let idxCast : Fin (m * n) ≃ Fin l.length := finCongr hl_len.symm
  let elem : Fin m → Fin n → ℕ := fun j t =>
    l.get (idxCast (finProdFinEquiv (j, t)))
  have helem_L : ∀ (j : Fin m) (t : Fin n), elem j t ∈ insert 0 G :=
    fun j t => hl_L _ (List.get_mem l _)
  let sGrp : Fin m → ℕ := fun j => ∑ t : Fin n, elem j t
  have hsGrp_sum : (∑ j : Fin m, sGrp j) = m * n := by
    have h1 : (∑ j : Fin m, sGrp j) = ∑ p : Fin m × Fin n, elem p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin m × Fin n => elem p.1 p.2)).symm
    rw [h1, ← finProdFinEquiv.symm.sum_comp]
    dsimp only [elem]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [← idxCast.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [sum_fin_list_get l, hl_sum]
  -- Pure `ℕ` prefix potential `T(r) = (m - r) * n + ∑_{i < r} sGrp i` for `0 ≤ r ≤ m`:
  let T : ℕ → ℕ := fun r =>
    (m - r) * n + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), sGrp i
  have hT_zero_eq_m : T 0 = T m := by
    have h0 : (Finset.univ.filter (fun i : Fin m => i.1 < 0)) = ∅ := by ext i; simp
    have hm_all : (Finset.univ.filter (fun i : Fin m => i.1 < m)) = Finset.univ := by
      ext i; simp
    dsimp [T]
    rw [h0, hm_all, Finset.sum_empty, hsGrp_sum]
    simp
  have hT_step : ∀ j : Fin m, T (j.1 + 1) + n = T j.1 + sGrp j := by
    intro j
    have hj_lt : j.1 < m := j.isLt
    have hfilt : (Finset.univ.filter (fun i : Fin m => i.1 < j.1 + 1)) =
        insert j (Finset.univ.filter (fun i : Fin m => i.1 < j.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases hij : i.1 = j.1
        · exact Or.inl (Fin.ext hij)
        · exact Or.inr (by omega)
      · rintro (rfl | hi) <;> omega
    have hj_not_mem : j ∉ Finset.univ.filter (fun i : Fin m => i.1 < j.1) := by simp
    dsimp [T]
    rw [hfilt, Finset.sum_insert hj_not_mem]
    have hmul_sub : (m - j.1) * n = (m - (j.1 + 1)) * n + n := by
      have hm_eq : m - j.1 = (m - (j.1 + 1)) + 1 := by omega
      rw [hm_eq, Nat.succ_mul]
    omega
  let tPos : Fin m → ℕ := fun k => T k.1
  let prevJ : Fin m → Fin m := fun k =>
    if h : 0 < k.1 then ⟨k.1 - 1, by omega⟩ else ⟨m - 1, by omega⟩
  refine ⟨hm_pos, hm_le_a, tPos, prevJ, elem, helem_L, fun k => ?_⟩
  by_cases hk0 : 0 < k.1
  · dsimp [tPos, prevJ]
    simp only [hk0, ↓reduceDIte]
    have h1 := hT_step ⟨k.1 - 1, by omega⟩
    dsimp at h1
    have hk_eq : k.1 - 1 + 1 = k.1 := by omega
    rwa [hk_eq] at h1
  · have hk_zero : k.1 = 0 := by omega
    dsimp [tPos, prevJ]
    simp only [hk0, ↓reduceDIte]
    rw [hk_zero, hT_zero_eq_m]
    have h1 := hT_step ⟨m - 1, by omega⟩
    dsimp at h1
    have hm_eq : m - 1 + 1 = m := by omega
    rwa [hm_eq] at h1

/-- Finite-window catalytic upper bound (`1 ≤ n ≤ N`): there exists an explicit commuting faithful
    catalyst of dimension `minCatDim (AddSubmonoid.closure ↑G) n` activating `X_S^{⊗ n} → Y_S^{⊗ n}`! -/
theorem exists_commuting_catalyst_le_window {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n : ℕ} (hn : 0 < n) (hn_le_N : n ≤ submonoidWindow hG_ne) :
    let m := minCatDim (AddSubmonoid.closure (G : Set ℕ)) n
    ∃ K : Experiment 2 m,
      IsFaithfulExperiment K ∧
      K 0 * K 1 = K 1 * K 0 ∧
      CatalyticConvertibleWith
        (expTensorPow (submonoidSourceExp hG_ne) n)
        (expTensorPow (submonoidTargetExp hG_ne) n) K := by
  obtain ⟨hm_pos, hm_le_a, tPos, prevJ, elem, helem_L, hcycle⟩ :=
    exists_minCatDim_cycle_table hG_ne hG_pos hn
  exact ⟨diagPosCatalyst tPos,
    isFaithful_diagPosCatalyst hm_pos tPos,
    diagPosCatalyst_comm tPos,
    catalyticConvertibleWith_diagPosCatalyst_of_cycle hG_ne hG_pos hn hn_le_N
      hm_pos hm_le_a tPos prevJ elem helem_L hcycle⟩

/-! ## 7. All-`n` Extension (`n > N`), Unassisted Equivalence `n ∈ S`, and Exact Deficit `M(n)` -/

/-- Eliminate a 1-dimensional faithful catalyst `K : Experiment 2 1` (`K l = 1`). -/
lemma exactConvertible_of_1d_faithful_catalyst {d₁ d₂ : ℕ}
    {A : Experiment 2 d₁} {B : Experiment 2 d₂}
    {K : Experiment 2 1} (hK : IsFaithfulExperiment K)
    (hconv : CatalyticConvertibleWith A B K) :
    ExactConvertible A B := by
  have hK_one : ∀ l : Fin 2, K l = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro l
    have htr : K l 0 0 = 1 := by
      have h := (hK l).2
      simpa [Matrix.trace, Matrix.diag] using h
    ext i j
    fin_cases i; fin_cases j
    simpa using htr
  have hA : ExactConvertible A (A ⊗ₑ K) :=
    ⟨equivCPTP (tensorRightOneEquiv d₁).symm, fun l => by
      dsimp [expTensor]; rw [hK_one l]; exact matTensor_right_one_symm_equiv (A l)⟩
  have hB : ExactConvertible (B ⊗ₑ K) B :=
    ⟨equivCPTP (tensorRightOneEquiv d₂), fun l => by
      dsimp [expTensor]; rw [hK_one l]; exact matTensor_right_one_equiv (B l)⟩
  exact (hA.trans hconv).trans hB

/-- Every block length `n ∈ AddSubmonoid.closure ↑G` is unassisted convertible `X_S^{⊗ n} → Y_S^{⊗ n}`! -/
theorem exactConvertible_submonoid_of_mem_closure {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n : ℕ} (hn_mem : n ∈ AddSubmonoid.closure (G : Set ℕ)) :
    ExactConvertible
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) n) := by
  refine AddSubmonoid.closure_induction
    (motive := fun k _ => ExactConvertible
      (expTensorPow (submonoidSourceExp hG_ne) k)
      (expTensorPow (submonoidTargetExp hG_ne) k))
    (fun g hg => ?_)
    (ExactConvertible.refl _)
    (fun _ _ _ _ h1 h2 => h1.expTensorPow_add h2)
    hn_mem
  have hg_G : g ∈ G := Finset.mem_coe.mp hg
  have hg_pos : 0 < g := hG_pos g hg_G
  have hg_le_N : g ≤ submonoidWindow hG_ne := by
    unfold submonoidWindow
    have ha_pos : 1 ≤ G.min' hG_ne := hG_pos _ (Finset.min'_mem G hG_ne)
    have hg_le_b : g ≤ G.max' hG_ne := Finset.le_max' G g hg_G
    nlinarith
  have hS_pos : ∃ x ∈ AddSubmonoid.closure (G : Set ℕ), 0 < x :=
    ⟨g, AddSubmonoid.subset_closure hg, hg_pos⟩
  have hm1 : minCatDim (AddSubmonoid.closure (G : Set ℕ)) g = 1 :=
    (minCatDim_eq_one_iff hS_pos g).mpr (AddSubmonoid.subset_closure hg)
  have hex : ∃ K : Experiment 2 (minCatDim (AddSubmonoid.closure (G : Set ℕ)) g),
      IsFaithfulExperiment K ∧
      K 0 * K 1 = K 1 * K 0 ∧
      CatalyticConvertibleWith
        (expTensorPow (submonoidSourceExp hG_ne) g)
        (expTensorPow (submonoidTargetExp hG_ne) g) K :=
    exists_commuting_catalyst_le_window hG_ne hG_pos hg_pos hg_le_N
  rw [hm1] at hex
  obtain ⟨K, hK_faith, _, hK_conv⟩ := hex
  exact exactConvertible_of_1d_faithful_catalyst hK_faith hK_conv

/-- **Exact Equal-Block Submonoid Equivalence (`additive spectra §1–§6`)**:
    For **every** `n ≥ 1` (and indeed every `n : ℕ`),
    `ExactConvertible (expTensorPow X_S n) (expTensorPow Y_S n) ↔ n ∈ AddSubmonoid.closure ↑G`! -/
theorem exactConvertible_submonoid_iff_mem {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) (n : ℕ) :
    ExactConvertible
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) n) ↔
      n ∈ AddSubmonoid.closure (G : Set ℕ) := by
  constructor
  · intro hconv
    by_cases hn0 : n = 0
    · subst hn0; exact AddSubmonoid.zero_mem _
    · exact mem_closure_of_exactConvertible_submonoid hG_ne hG_pos (Nat.pos_of_ne_zero hn0) hconv
  · exact exactConvertible_submonoid_of_mem_closure hG_ne hG_pos

/-- **All-`n` Commuting Catalytic Upper Bound (`additive spectra §6`)**:
    For **every** `n ≥ 1`, there exists an explicit commuting faithful catalyst of exact minimum
    dimension `minCatDim (AddSubmonoid.closure ↑G) n` activating `X_S^{⊗ n} → Y_S^{⊗ n}`! -/
theorem exists_commuting_catalyst_all_n {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n : ℕ} (hn : 0 < n) :
    let m := minCatDim (AddSubmonoid.closure (G : Set ℕ)) n
    ∃ K : Experiment 2 m,
      IsFaithfulExperiment K ∧
      K 0 * K 1 = K 1 * K 0 ∧
      CatalyticConvertibleWith
        (expTensorPow (submonoidSourceExp hG_ne) n)
        (expTensorPow (submonoidTargetExp hG_ne) n) K := by
  let S := AddSubmonoid.closure (G : Set ℕ)
  let a := G.min' hG_ne
  let b := G.max' hG_ne
  let N := submonoidWindow hG_ne
  by_cases hn_le : n ≤ N
  · exact exists_commuting_catalyst_le_window hG_ne hG_pos hn hn_le
  · -- `n > N = a * b + a`: split `n = (n - r) + r` with `r ∈ (a * b, a * b + a]`, `n - r ∈ S`, `minCatDim S r = minCatDim S n`!
    have ha_in_G : a ∈ G := Finset.min'_mem G hG_ne
    have ha_pos : 0 < a := hG_pos a ha_in_G
    have hb_pos : 0 < b := hG_pos b (Finset.max'_mem G hG_ne)
    have ha_in_S : a ∈ S := AddSubmonoid.subset_closure (Finset.mem_coe.mpr ha_in_G)
    have hS_pos : ∃ x ∈ S, 0 < x := ⟨a, ha_in_S, ha_pos⟩
    let m₀ := n - (a * b + 1)
    let r := (a * b + 1) + m₀ % a
    have hmod_lt : m₀ % a < a := Nat.mod_lt m₀ ha_pos
    have hr_pos : 0 < r := by dsimp [r]; omega
    have hN_eq : N = a * b + a := rfl
    have hr_le_N : r ≤ N := by rw [hN_eq]; dsimp [r]; omega
    have hr_le_n : r ≤ n := by
      have : N < n := not_le.mp hn_le
      omega
    have hn_sub_r : n - r = a * (m₀ / a) := by
      have hdiv := Nat.div_add_mod m₀ a
      have hn_eq : n = (a * b + 1) + m₀ := by
        have : a * b + 1 ≤ n := by
          have : a * b + a < n := not_le.mp hn_le
          omega
        dsimp [m₀]; omega
      dsimp [r]
      omega
    have hsub_in_S : n - r ∈ S := by
      rw [hn_sub_r, mul_comm, ← smul_eq_mul]
      exact nsmul_mem ha_in_S (m₀ / a)
    have hn_mod_r : n % a = r % a := by
      have hn_add : n = r + a * (m₀ / a) := by omega
      rw [hn_add, mul_comm a, Nat.add_mul_mod_self_right]
    have hmin_eq : minCatDim S r = minCatDim S n := by
      have hiff : ∀ k : ℕ, 0 < k → (k * r ∈ S ↔ k * n ∈ S) := by
        intro k hk
        have hkr_ge : (a - 1) * b ≤ k * r := by
          have hr_ge : a * b + 1 ≤ r := by dsimp [r]; omega
          have h1 : r ≤ k * r := Nat.le_mul_of_pos_left r hk
          have h2 : (a - 1) * b ≤ a * b := Nat.mul_le_mul_right b (Nat.sub_le a 1)
          omega
        have hkn_ge : (a - 1) * b ≤ k * n :=
          le_trans hkr_ge (Nat.mul_le_mul_left k hr_le_n)
        have hk_mod : (k * r) % a = (k * n) % a := by
          rw [Nat.mul_mod k r a, Nat.mul_mod k n a, hn_mod_r]
        exact ⟨fun h1 => mem_closure_of_mod_eq_above hG_ne hG_pos h1 hkn_ge hk_mod.symm,
               fun h2 => mem_closure_of_mod_eq_above hG_ne hG_pos h2 hkr_ge hk_mod⟩
      apply le_antisymm
      · exact minCatDim_le_of_mul_mem (minCatDim_pos hS_pos n)
          ((hiff _ (minCatDim_pos hS_pos n)).mpr (minCatDim_mul_mem hS_pos n))
      · exact minCatDim_le_of_mul_mem (minCatDim_pos hS_pos r)
          ((hiff _ (minCatDim_pos hS_pos r)).mp (minCatDim_mul_mem hS_pos r))
    obtain ⟨Kr, hKr_faith, hKr_comm, hKr_conv⟩ :=
      exists_commuting_catalyst_le_window hG_ne hG_pos hr_pos hr_le_N
    have hfree := exactConvertible_submonoid_of_mem_closure hG_ne hG_pos hsub_in_S
    let X := submonoidSourceExp hG_ne
    let Y := submonoidTargetExp hG_ne
    let d := submonoidDim hG_ne
    -- Parallel tensor `(X^{n-r} → Y^{n-r}) ⊗ ((X^r ⊗ Kr) → (Y^r ⊗ Kr))` reassociated to `X^n ⊗ Kr → Y^n ⊗ Kr`:
    have hn_split : n = (n - r) + r := (Nat.sub_add_cancel hr_le_n).symm
    have hconv_n : CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) Kr := by
      rw [hn_split]
      have h1 : ExactConvertible
          (expTensorPow X ((n - r) + r) ⊗ₑ Kr)
          ((expTensorPow X (n - r) ⊗ₑ expTensorPow X r) ⊗ₑ Kr) :=
        (expTensorPow_add_exactConvertible X (n - r) r).1.tensor (ExactConvertible.refl Kr)
      have h2 : ExactConvertible
          ((expTensorPow X (n - r) ⊗ₑ expTensorPow X r) ⊗ₑ Kr)
          (expTensorPow X (n - r) ⊗ₑ (expTensorPow X r ⊗ₑ Kr)) :=
        ⟨equivCPTP (tensorAssocEquiv (d ^ (n - r)) (d ^ r) (minCatDim S r)),
         fun l => matTensor_assoc_equiv _ _ _⟩
      have h3 : ExactConvertible
          (expTensorPow X (n - r) ⊗ₑ (expTensorPow X r ⊗ₑ Kr))
          (expTensorPow Y (n - r) ⊗ₑ (expTensorPow Y r ⊗ₑ Kr)) :=
        hfree.tensor hKr_conv
      have h4 : ExactConvertible
          (expTensorPow Y (n - r) ⊗ₑ (expTensorPow Y r ⊗ₑ Kr))
          ((expTensorPow Y (n - r) ⊗ₑ expTensorPow Y r) ⊗ₑ Kr) :=
        ⟨equivCPTP (tensorAssocEquiv (d ^ (n - r)) (d ^ r) (minCatDim S r)).symm,
         fun l => matTensor_assoc_symm_equiv _ _ _⟩
      have h5 : ExactConvertible
          ((expTensorPow Y (n - r) ⊗ₑ expTensorPow Y r) ⊗ₑ Kr)
          (expTensorPow Y ((n - r) + r) ⊗ₑ Kr) :=
        (expTensorPow_add_exactConvertible Y (n - r) r).2.tensor (ExactConvertible.refl Kr)
      exact (((h1.trans h2).trans h3).trans h4).trans h5
    change ∃ K : Experiment 2 (minCatDim S n),
      IsFaithfulExperiment K ∧ K 0 * K 1 = K 1 * K 0 ∧
      CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K
    rw [← hmin_eq]
    exact ⟨Kr, hKr_faith, hKr_comm, hconv_n⟩

/-- Single-copy catalytic activation `X_S ⊗ₑ geomUniformExp a → Y_S ⊗ₑ geomUniformExp a` (`additive spectra §7`). -/
lemma catalyticConvertibleWith_single_geomUniformExp {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) :
    CatalyticConvertibleWith
      (submonoidSourceExp hG_ne)
      (submonoidTargetExp hG_ne)
      (geomUniformExp (G.min' hG_ne)) := by
  let a := G.min' hG_ne
  have ha_in_G : a ∈ G := Finset.min'_mem G hG_ne
  have ha_pos : 0 < a := hG_pos a ha_in_G
  have h1_le_N : 1 ≤ submonoidWindow hG_ne := by
    unfold submonoidWindow
    have hb_pos : 1 ≤ G.max' hG_ne := hG_pos _ (Finset.max'_mem G hG_ne)
    nlinarith
  let tPos : Fin a → ℕ := fun k => k.1
  let prevJ : Fin a → Fin a := fun k =>
    if h : k.1 + 1 < a then ⟨k.1 + 1, h⟩ else ⟨0, ha_pos⟩
  let elem : Fin a → Fin 1 → ℕ := fun j _ => if j.1 = 0 then a else 0
  have helem_L : ∀ (j : Fin a) (t : Fin 1), elem j t ∈ insert 0 G := by
    intro j _
    dsimp [elem]
    split_ifs
    · exact Finset.mem_insert_of_mem ha_in_G
    · exact Finset.mem_insert_self 0 G
  have hcycle : ∀ k : Fin a, tPos k + 1 = tPos (prevJ k) + ∑ t : Fin 1, elem (prevJ k) t := by
    intro k
    rw [Fin.sum_univ_one]
    dsimp [tPos, prevJ, elem]
    by_cases hk : k.1 + 1 < a
    · simp only [hk, ↓reduceDIte]
      simp
    · have hk_eq : k.1 + 1 = a := by have := k.isLt; omega
      simp only [hk, ↓reduceDIte, ↓reduceIte]
      omega
  have hpow1 := catalyticConvertibleWith_diagPosCatalyst_of_cycle hG_ne hG_pos
    (by decide : 0 < 1) h1_le_N ha_pos (le_refl a) tPos prevJ elem helem_L hcycle
  rw [diagPosCatalyst_id_eq_geomUniformExp a] at hpow1
  let X := submonoidSourceExp hG_ne
  let Y := submonoidTargetExp hG_ne
  let d := submonoidDim hG_ne
  let Ka := geomUniformExp a
  have hX1_base : ExactConvertible X (expTensorPow X 1) :=
    ⟨equivCPTP (tensorLeftOneEquiv d).symm, fun l => matTensor_left_one_symm_equiv (X l)⟩
  have hY1_base : ExactConvertible (expTensorPow Y 1) Y :=
    ⟨equivCPTP (tensorLeftOneEquiv d), fun l => matTensor_left_one_equiv (Y l)⟩
  have hX1 : ExactConvertible (X ⊗ₑ Ka) (expTensorPow X 1 ⊗ₑ Ka) :=
    hX1_base.tensor (ExactConvertible.refl Ka)
  have hY1 : ExactConvertible (expTensorPow Y 1 ⊗ₑ Ka) (Y ⊗ₑ Ka) :=
    hY1_base.tensor (ExactConvertible.refl Ka)
  exact (hX1.trans hpow1).trans hY1

/-- **Unassisted `n → n - 1` Deficit-At-Most-One Theorem (`additive spectra §7`)**:
    For **every** `n ≥ 1`, `n` copies of `submonoidSourceExp` convert unassisted to `n - 1` copies
    of `submonoidTargetExp` (`ExactConvertible (expTensorPow X_S n) (expTensorPow Y_S (n - 1))`)! -/
theorem exactConvertible_submonoid_pred {G : Finset ℕ} (hG_ne : G.Nonempty)
    (hG_pos : ∀ g ∈ G, 0 < g) {n : ℕ} (hn : 0 < n) :
    ExactConvertible
      (expTensorPow (submonoidSourceExp hG_ne) n)
      (expTensorPow (submonoidTargetExp hG_ne) (n - 1)) := by
  let a := G.min' hG_ne
  have ha_pos : 0 < a := hG_pos a (Finset.min'_mem G hG_ne)
  let X := submonoidSourceExp hG_ne
  let Y := submonoidTargetExp hG_ne
  let d := submonoidDim hG_ne
  let Ka := geomUniformExp a
  have hprep : ExactConvertible X Ka := exactConvertible_source_to_min_geomUniformExp hG_ne hG_pos
  have hcat : ExactConvertible (X ⊗ₑ Ka) (Y ⊗ₑ Ka) :=
    catalyticConvertibleWith_single_geomUniformExp hG_ne hG_pos
  -- Prove `ExactConvertible (expTensorPow X (k + 1)) (expTensorPow Y k ⊗ₑ Ka)` by induction on `k`:
  have hiter : ∀ k : ℕ,
      ExactConvertible (expTensorPow X (k + 1)) (expTensorPow Y k ⊗ₑ Ka) := by
    intro k
    induction k with
    | zero =>
      have hX1 : ExactConvertible (expTensorPow X 1) X :=
        ⟨equivCPTP (tensorLeftOneEquiv d), fun l => matTensor_left_one_equiv (X l)⟩
      have hY0 : ExactConvertible Ka (expTensorPow Y 0 ⊗ₑ Ka) :=
        ⟨equivCPTP (tensorLeftOneEquiv a).symm, fun l => matTensor_left_one_symm_equiv (Ka l)⟩
      exact (hX1.trans hprep).trans hY0
    | succ k ih =>
      -- `X^{k + 2} = X^{k + 1} ⊗ X → (Y^k ⊗ Ka) ⊗ X ≃ Y^k ⊗ (Ka ⊗ X) ≃ Y^k ⊗ (X ⊗ Ka) → Y^k ⊗ (Y ⊗ Ka) ≃ (Y^k ⊗ Y) ⊗ Ka = Y^{k + 1} ⊗ Ka`!
      have h1 : ExactConvertible (expTensorPow X (k + 2)) ((expTensorPow Y k ⊗ₑ Ka) ⊗ₑ X) :=
        ih.tensor (ExactConvertible.refl X)
      have h2 : ExactConvertible
          ((expTensorPow Y k ⊗ₑ Ka) ⊗ₑ X)
          (expTensorPow Y k ⊗ₑ (Ka ⊗ₑ X)) :=
        ⟨equivCPTP (tensorAssocEquiv (d ^ k) a d), fun l => matTensor_assoc_equiv _ _ _⟩
      have hswap : ExactConvertible (Ka ⊗ₑ X) (X ⊗ₑ Ka) :=
        ⟨equivCPTP (tensorCommEquiv a d), fun l => matTensor_comm_equiv (Ka l) (X l)⟩
      have h3 : ExactConvertible
          (expTensorPow Y k ⊗ₑ (Ka ⊗ₑ X))
          (expTensorPow Y k ⊗ₑ (Y ⊗ₑ Ka)) :=
        (ExactConvertible.refl (expTensorPow Y k)).tensor (hswap.trans hcat)
      have h4 : ExactConvertible
          (expTensorPow Y k ⊗ₑ (Y ⊗ₑ Ka))
          (expTensorPow Y (k + 1) ⊗ₑ Ka) :=
        ⟨equivCPTP (tensorAssocEquiv (d ^ k) d a).symm, fun l => matTensor_assoc_symm_equiv _ _ _⟩
      exact ((h1.trans h2).trans h3).trans h4
  -- Discard `Ka` via `discardCPTP a` + `tensorRightOneEquiv`:
  have hKa_tr : ∀ l : Fin 2, Matrix.trace (Ka l) = 1 :=
    fun l => (isFaithful_geomUniformExp ha_pos l).2
  have hdisc : ExactConvertible (expTensorPow Y (n - 1) ⊗ₑ Ka) (expTensorPow Y (n - 1)) := by
    have h1 : ExactConvertible (expTensorPow Y (n - 1) ⊗ₑ Ka)
        (expTensorPow Y (n - 1) ⊗ₑ (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))) :=
      ⟨(CPTPMap.id (d ^ (n - 1))).tensor (discardCPTP a), fun l => by
        dsimp [expTensor]
        rw [CPTPMap.tensor_apply, CPTPMap.id_apply, discardCPTP_apply, hKa_tr l, one_smul]⟩
    have h2 : ExactConvertible
        (expTensorPow Y (n - 1) ⊗ₑ (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        (expTensorPow Y (n - 1)) :=
      ⟨equivCPTP (tensorRightOneEquiv (d ^ (n - 1))),
       fun l => matTensor_right_one_equiv _⟩
    exact h1.trans h2
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hmain := (hiter (n - 1)).trans hdisc
  rwa [hn_eq] at hmain

/-! ## 8. Pillar II Zero-Assumption Master Theorem (`additive spectra`) -/

/-- **Pillar II Master Theorem (`additive spectra`) — Arbitrary Positive-Containing Additive Submonoid Realization**:
    For **every** additive submonoid `S : AddSubmonoid ℕ` containing at least one positive integer
    (`∃ a ∈ S, 0 < a`, with **zero extra assumptions**), there exists a dimension `d ≥ 4` and an
    explicit rational, faithful, bilateral-irreducible binary quantum experiment pair
    `(X, Y) : Experiment 2 d × Experiment 2 d` such that simultaneously for **every** integer `n ≥ 1`:
    1. **Exact Equal-Block Submonoid Realization**:
       `ExactConvertible (expTensorPow X n) (expTensorPow Y n) ↔ n ∈ S`;
    2. **Exact Optimal Unassisted Output Count `M(n) = n - 1_{n ∉ S}`**:
       - `ExactConvertible (expTensorPow X n) (expTensorPow Y (n - 1))` always holds;
       - for all `m > n`, `¬ ExactConvertible (expTensorPow X n) (expTensorPow Y m)`;
       - hence the maximum achievable unassisted output count is `n` when `n ∈ S` and `n - 1` when `n ∉ S`;
    3. **Exact Minimum Catalytic Dimension Formula `dim_min^cat(n → n) = minCatDim S n`**:
       - there exists a **commuting faithful** catalyst `K : Experiment 2 (minCatDim S n)`
         (`K 0 * K 1 = K 1 * K 0`) achieving `CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K`;
       - **every** finite-dimensional pairwise non-orthogonal quantum catalyst `K' : Experiment 2 d_c`
         (including distinct or singular supports and arbitrary non-commuting quantum states) achieving
         `CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K'` satisfies
         `minCatDim S n ≤ d_c`. -/
theorem binaryCat_submonoid_realization_master (S : AddSubmonoid ℕ)
    (hS : ∃ a ∈ S, 0 < a) :
    ∃ (d : ℕ) (X Y : Experiment 2 d),
      4 ≤ d ∧
      (∀ (l : Fin 2) (i j : Fin d),
        (∃ q : ℚ, X l i j = (q : ℂ)) ∧ (∃ q : ℚ, Y l i j = (q : ℂ))) ∧
      IsFaithfulExperiment X ∧
      IsFaithfulExperiment Y ∧
      IsIrreducibleExperiment X ∧
      IsIrreducibleExperiment Y ∧
      (∀ n : ℕ, 0 < n →
        (ExactConvertible (expTensorPow X n) (expTensorPow Y n) ↔ n ∈ S) ∧
        ExactConvertible (expTensorPow X n) (expTensorPow Y (n - 1)) ∧
        (∀ m : ℕ, n < m → ¬ ExactConvertible (expTensorPow X n) (expTensorPow Y m)) ∧
        (∃ K : Experiment 2 (minCatDim S n),
          IsFaithfulExperiment K ∧
          K 0 * K 1 = K 1 * K 0 ∧
          CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K) ∧
        (∀ (d_c : ℕ) (K' : Experiment 2 d_c),
          IsPairwiseNonOrthogonal K' →
          CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K' →
          minCatDim S n ≤ d_c)) := by
  obtain ⟨G, hG_ne, hG_pos, hG_closure⟩ := exists_pos_finset_generators_of_addSubmonoid S hS
  subst hG_closure
  refine ⟨submonoidDim hG_ne, submonoidSourceExp hG_ne, submonoidTargetExp hG_ne,
    submonoidDim_ge_four hG_ne hG_pos,
    submonoid_experiments_entries_rational hG_ne,
    isFaithful_submonoidSourceExp hG_ne,
    isFaithful_submonoidTargetExp hG_ne hG_pos,
    (isIrreducible_submonoidExperiments hG_ne hG_pos).1,
    (isIrreducible_submonoidExperiments hG_ne hG_pos).2,
    fun n hn => ⟨exactConvertible_submonoid_iff_mem hG_ne hG_pos n,
      exactConvertible_submonoid_pred hG_ne hG_pos hn,
      fun m hnm => not_exactConvertible_submonoid_gt hG_ne hG_pos hnm,
      exists_commuting_catalyst_all_n hG_ne hG_pos hn,
      fun _ K' hK' hconv => minCatDim_le_of_nonorthogonal_catalyst hG_ne hG_pos hn K' hK' hconv⟩⟩

end QuantumCat
