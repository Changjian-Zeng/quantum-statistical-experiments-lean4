import NcPathPacket

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
variable {T : Type} [Preorder T] {n k : ℕ} {a ε s : ℝ}
    {γ : T → ℝ} {b t z : T}

inductive PathForm {T : Type} [Preorder T] (D : Type) [Fintype D] [DecidableEq D]
    (m l g : ℕ) (γ : T → ℝ) : T → Super m D Unit Unit → Prop where
  | plain (t : T) (A : CPTPMap (Space m D Unit) (Space m D Unit))
      (hd : KrausDegree g A.toCPMap) :
      PathForm D m l g γ t (SuperMat m D Unit Unit A.toLinearMap)
  | branch {U Q ι κ : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
      [Fintype ι] [Fintype κ] {r t : T} (hrt : r < t) (f : PathFrame D U Q)
      (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
      (hw : KrausDegree g W.toCPMap)
      (q : ι → ℝ) (p : ι → κ → ℝ) (F : ι → κ → Super m D Unit Unit)
      (hq : ∑ i, |q i| ≤ 3) (hp : ∀ i, ∑ j, |p i j| ≤ 1)
      (sub : ∀ i j, p i j ≠ 0 → PathForm D m l g γ r (F i j)) :
      PathForm D m l g γ t (PathPacket f W (γ r) q p F)

scoped notation "PathRank" => (fun {T : Type} [Preorder T] (i : T) =>
  Nat.card (Subtype (fun j => j < i)))

theorem path_rank_lt [Fintype T] {i j : T} (hij : i < j) : PathRank i < PathRank j := by
  classical
  dsimp only
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 hij⟩,?_⟩
  intro hh
  exact lt_irrefl i (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,hij⟩))).2

theorem path_rank_le [Fintype T] (i : T) : PathRank i ≤ Fintype.card T := by
  classical
  dsimp only
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact card_le_univ _

scoped notation "PathWeight" => (fun (D : Type) [Fintype D] (x : ℝ) (k : ℕ) =>
  DimCd (Fintype.card D) ^ k * FloorRate D x)

scoped notation "PathLimit" => (fun (E : ℝ) (n : ℕ) => 6^n * E^(2*n+1))

theorem path_limit_succ (E : ℝ) (n : ℕ) :
    6 * E^2 * PathLimit E n = PathLimit E (n+1) := by
  dsimp only
  rw [show 2*(n+1)+1 = 2 + (2*n+1) by omega, pow_add, pow_succ]
  ring

theorem path_limit_one (hE : 1 ≤ E) (n : ℕ) : 1 ≤ PathLimit E n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hE)

theorem path_limit_mono (hE : 1 ≤ E) (hn : n ≤ k) : PathLimit E n ≤ PathLimit E k :=
  mul_le_mul (pow_le_pow_right₀ (by norm_num) hn)
    (pow_le_pow_right₀ hE (by omega)) (pow_nonneg (zero_le_one.trans hE) _) (by positivity)

omit [DecidableEq D] in
theorem path_weight_succ (D : Type) [Fintype D] (x : ℝ) (k : ℕ) :
    DimCd (Fintype.card D) * PathWeight D x k = PathWeight D x (k+1) := by
  dsimp only
  rw [pow_succ' _ k,← mul_assoc]

end NoncommutingTargetRates
