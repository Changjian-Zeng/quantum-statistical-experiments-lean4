import NxSelectRare

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

open Polynomial SymmetricCondition

scoped notation "SelectCols" => (fun {m n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (P : Sq D) (f : Fin n → Finset (Fin m) → ℝ) =>
  (CPMap.mk n (fun i => OccupSum P (f i)) : CPMap (Fin m → D) (Fin m → D)))

structure SelectLegal (P : Sq D) (S : Sx) (d : ℕ) (M : Sq W) : Prop where
  span : M ∈ OccupSpan (Fin m) P d
  degree : M ∈ degreeSpace D m d
  adj : Mᴴ = M
  fixed : OccupQ P S * M = M
  fixed' : M * OccupQ P S = M
  safe : ∀ (V : Sq D), Commute P V → ∀ l,
    RareProj V m l * M * RareProj V m l = M * RareProj V m l

theorem select_legal (hp : P * P = P) (ha : Pᴴ = P) (S : Sx) (f : Sx → ℝ)
    (hl : Low d f) (ho : ∀ U, ¬ S ⊆ U → f U = 0) :
    SelectLegal P S d (OccupSum P f) := by
  have hs := hl.occup_span hp
  obtain ⟨hf,hf'⟩ := occup_q_fix hp S f ho
  refine ⟨hs,select_occup_degree P m d hs,occup_sum_star ha f,hf,hf',
    ?_⟩
  intro V hv l
  apply select_rare_fix hs hv

theorem select_main (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (S : Sx)
    (hs : S.card ≤ K/3) :
    let Φ := SelectCols P (h.main.col S)
    Φ.krausSum = OccupQ P S * aeval (OccupCount (Fin m) P) (SelectP m K * h.c S.card) ∧
    (∀ i, SelectLegal P S (K+(K+h.d)) (Φ.kraus i)) ∧
    (S.card < K/3 → Φ.kraus 0 * RestMode P S = Occup P S ∧
      ∀ i, i.val ≠ 0 → Φ.kraus i * RestMode P S = 0) := by
  refine ⟨?_,fun i => select_legal hp ha S _ (h.main.low S hs i) (h.main.off S i),?_⟩
  · apply occup_square_sum hp ha S _ (h.main.col S)
    intro A
    rw [eval_mul]
    exact h.main.coeff S hs A
  intro hl
  have he := lift_first hp S (h.main.col S) (h.main.off S) (h.main.first S hl) (h.main.rest S)
  rw [Complex.ofReal_one,one_smul] at he
  exact he

theorem select_test (h : Bx) (hp : P * P = P) (ha : Pᴴ = P)
    (J : CountBlock (Fin m) K) (i : CountIndex (countPairs J.val (K/3) g)) :
    let Φ := SelectCols P ((h.tests.cols J).col i)
    Φ.krausSum = OccupQ P J.val * aeval (OccupCount (Fin m) P)
      (CountPoly (countPairs J.val (K/3) g) b (Real.exp (-r * K / 8))
        (fun x => h.tests.w x.1.card x.2.card) i) ∧
    ∀ j, SelectLegal P J.val (K+(K+h.d)) (Φ.kraus j) := by
  let C := h.tests.cols J
  exact ⟨occup_square_sum hp ha J.val _ (C.col i) (C.coeff i),fun j =>
    select_legal hp ha J.val _ (C.low i j) (C.off i j)⟩

end NoncommutingTargetRates
