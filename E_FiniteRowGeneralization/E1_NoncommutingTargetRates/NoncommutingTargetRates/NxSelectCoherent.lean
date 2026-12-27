import NxSelectHead

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

variable {Q : Type} [Fintype Q] [DecidableEq Q]

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))
local notation "R" => Register m l Q


theorem select_coherent (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (hlow : l < K/3)
    (A : Sx × Sx → Sq W)
    (hc : ∀ x ∈ countPairs univ (K/3) g, ∀ U : Sx, Commute (A x) (Occup P U))
    (hf : ∀ x ∈ countPairs univ (K/3) g, A x * OccupQ P x.2 = A x)
    (L : Ms → CPMap W W) (hl : ∀ S, (L S).krausSum * OccupQ P S.val =
      SelectMain K g A S.val * OccupQ P S.val)
    (T : ∀ J : Js, Is J → CPMap W W)
    (ht : ∀ J i, (T J i).krausSum * OccupQ P J.val =
      SelectTest K g b r A J.val i * OccupQ P J.val)
    (B : Matrix (W × R) W ℂ)
    (he : ∀ S : Ms, ∀ hs : S.val.card ≤ l,
      ∃ e : Fin (L S).krausLen ≃ (↥S.val → Q),
        ∀ j, (L S).kraus j * Occup P S.val =
          B.submatrix (fun x => (x,(⟨⟨S.val,hs⟩,e j⟩ : R))) id) :
    ∃ F : CPTPMap W (W × R),
      (∀ k o, let M := (F.kraus k).submatrix (fun x => (x,o)) id
        M = 0 ∨ SelectPath h P L T M) ∧
      ∃ hn : 0 < F.krausLen,
        F.kraus ⟨0,hn⟩ * RareProj P m l = B ∧
        ∀ k, k.val ≠ 0 → F.kraus k * RareProj P m l = 0 := by
  obtain ⟨Y,hy,hy'⟩ := select_junk h hp ha hlow A hc hf L hl T ht
  obtain ⟨H,hH,hH',hE⟩ := select_head h hp ha hlow L T B he
  let a : R := ⟨⟨∅,by simp⟩,fun i => False.elim (notMem_empty _ i.property)⟩
  rw [← hH] at hy
  obtain ⟨F,hn,hF,hF'⟩ := select_merge a H Y hy
  refine ⟨F,?_,hn,by rw [hF,hE],?_⟩
  · intro k o
    by_cases hk : k.val = 0
    · have hk' : k = ⟨0,hn⟩ := Fin.ext hk
      rw [hk',hF]
      exact Or.inr (hH' o)
    obtain ⟨j,hj⟩ := hF' k hk
    have hh : (F.kraus k).submatrix (fun x => (x,o)) id =
        if o = a then Y.kraus j else 0 := by
      rw [hj]
      rfl
    rw [hh]
    split
    · exact (hy' j).1
    exact Or.inl rfl
  intro k hk
  obtain ⟨j,hj⟩ := hF' k hk
  rw [hj]
  exact select_at_zero a _ _ (hy' j).2

end NoncommutingTargetRates
