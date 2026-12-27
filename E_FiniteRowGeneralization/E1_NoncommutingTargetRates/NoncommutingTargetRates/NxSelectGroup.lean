import NxSelectBalance

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)

scoped notation "SelectMain" => (fun {m : ℕ} {D : Type} [DecidableEq D]
    (K g : ℕ) (A : Finset (Fin m) × Finset (Fin m) → Sq (Fin m → D))
    (S : Finset (Fin m)) =>
  (1 : Sq (Fin m → D)) + ∑ x ∈ countPairs Finset.univ (K/3) g with Prod.fst x = S, A x)

scoped notation "SelectTest" => (fun {m : ℕ} {D : Type} [DecidableEq D]
    (K g : ℕ) (b r : ℝ) (A : Finset (Fin m) × Finset (Fin m) → Sq (Fin m → D))
    (J : Finset (Fin m)) =>
  CountEffect (countPairs J (K/3) g) b (Real.exp (-r * K / 8)) (1:Sq (Fin m → D)) A)

theorem select_by_size {Y : Type} [AddCommMonoid Y] (L : ℕ) (F : Sx → Y) :
    (∑ S : SlotSets m L, F S.val) =
      ∑ s ∈ range (L+1), ∑ S : CountBlock (Fin m) s, F S.val := by
  let H := univ.filter (fun S : Sx => S.card ≤ L)
  rw [← sum_subtype H (p := fun t => t.card ≤ L) (by simp [H]) F]
  have hb : ∀ i ∈ H, i.card ∈ range (L+1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  rw [← sum_fiberwise_of_maps_to hb F]
  refine sum_congr rfl fun s hs => ?_
  have ht : H.filter (fun t => t.card = s) = (univ : Sx).powersetCard s := by
    ext t
    simp only [H,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact and_iff_right_of_imp fun he => he.le.trans (Nat.le_of_lt_succ (mem_range.mp hs))
  rw [ht]
  exact sum_subtype _ (fun _ => Iff.rfl) F

theorem select_by_pair {Y : Type} [AddCommMonoid Y] (L g : ℕ)
    (F : Sx → Sx × Sx → Y) :
    (∑ S : SlotSets m L, ∑ x ∈ countPairs univ L g with x.1 = S.val, F S.val x) =
      ∑ x ∈ countPairs univ L g, F x.1 x := by
  let H := univ.filter (fun S : Sx => S.card ≤ L)
  have hb : ∀ x ∈ countPairs (univ : Sx) L g, x.1 ∈ H :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,(count_mem.mp hx).2.2.1.le⟩
  rw [← sum_fiberwise_of_maps_to hb (fun x => F x.1 x),
    sum_subtype H (p := fun t => t.card ≤ L) (by simp [H])]
  refine sum_congr rfl fun S _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

theorem select_gram_add {n : ℕ} (P : Sq D) (f : Fin n → Sx → ℝ)
    (A B : Sq W) :
    SelectGram P f (A+B) = SelectGram P f A + SelectGram P f B := by
  simp only [Matrix.mul_add,Matrix.add_mul,sum_add_distrib]

theorem select_gram_sum {n : ℕ} (f : Fin n → Sx → ℝ) {Y : Type} (s : Finset Y)
    (A : Y → Sq W) :
    SelectGram P f (∑ x ∈ s, A x) = ∑ x ∈ s, SelectGram P f (A x) := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; rw [Matrix.mul_sum]
  rw [Matrix.sum_mul]

theorem select_group_aux {Y : Type} [AddCommMonoid Y]
    (L g : ℕ) (F H : Sx → Y) (B : Sx → Sx × Sx → Y)
    (he : ∀ S, F S = H S + ∑ x ∈ countPairs univ L g with x.1 = S, B S x) :
    (∑ S : SlotSets m L, F S.val) =
      (∑ s ∈ range (L+1), ∑ S : CountBlock (Fin m) s, H S.val) +
      ∑ x ∈ countPairs univ L g, B x.1 x := by
  simp only [he,sum_add_distrib]
  rw [select_by_size L H,select_by_pair L g B]

omit [Fintype D] in
theorem select_group_additive (K g : ℕ) (A : Sx × Sx → Sq W) (F : Sx → Sq W → Sq W)
    (ha : ∀ S B C, F S (B+C) = F S B + F S C)
    (hs : ∀ S (T : Finset (Sx × Sx)), F S (∑ x ∈ T, A x) = ∑ x ∈ T, F S (A x)) :
    (∑ S : SlotSets m (K/3), F S.val (SelectMain K g A S.val)) =
    (∑ s ∈ range (K/3+1), ∑ S : CountBlock (Fin m) s, F S.val 1) +
      ∑ x ∈ countPairs univ (K/3) g, F x.1 (A x) := by
  refine select_group_aux (m := m) (Y := Sq W) (K/3) g
    (fun S => F S (SelectMain K g A S)) (fun S => F S 1)
    (fun S x => F S (A x)) ?_
  intro S
  rw [ha,hs]

theorem select_group (h : CountSelector (Fin m) m K g b r) (P : Sq D) (A : Sx × Sx → Sq W) :
    (∑ S : SlotSets m (K/3), SelectGram P (h.main.col S.val) (SelectMain K g A S.val)) =
    (∑ s ∈ range (K/3+1), ∑ S : CountBlock (Fin m) s,
      SelectGram P (h.main.col S.val) 1) +
      ∑ x ∈ countPairs univ (K/3) g, SelectGram P (h.main.col x.1) (A x) := by
  let F := fun (S : Sx) (E : Sq W) => SelectGram P (h.main.col S) E
  have ha (S : Sx) (B C : Sq W) : F S (B+C) = F S B + F S C :=
    select_gram_add P (h.main.col S) B C
  have hs (S : Sx) (T : Finset (Sx × Sx)) :
      F S (∑ x ∈ T, A x) = ∑ x ∈ T, F S (A x) := by
    exact select_gram_sum (P := P) (h.main.col S) T A
  have he := select_group_additive K g A F ha hs
  dsimp only [F] at he ⊢
  exact he

end NoncommutingTargetRates
