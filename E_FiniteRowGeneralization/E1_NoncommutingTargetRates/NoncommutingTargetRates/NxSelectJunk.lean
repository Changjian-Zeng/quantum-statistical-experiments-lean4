import NxSelectSplit

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

variable {O : Type} [Fintype O] [DecidableEq O] 

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))


scoped notation "SelectHead" => (fun {m K g l : ℕ} {b r : ℝ}
    {D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    (h : CountSelector (Fin m) m K g b r) (P : Sq D)
    (L : SlotSets m (K/3) → CPMap (Fin m → D) O) (hl : l < K/3)
    (S : SlotSets m l) (j : Fin (CPMap.krausLen (L (selectPad hl S)))) =>
  CPMap.kraus (L (selectPad hl S)) j *
    OccupSum P (CountMain.col (CountSelector.main h) (Subtype.val S) 0))

theorem select_front (h : Bx) (hp : P * P = P) (A : Sx × Sx → Sq W)
    (S : Ms) (F : CPMap W O)
    (he : F.krausSum * OccupQ P S.val = SelectMain K g A S.val * OccupQ P S.val) :
    (∑ i, ∑ j, (F.kraus j * OccupSum P (h.main.col S.val i))ᴴ *
      (F.kraus j * OccupSum P (h.main.col S.val i))) =
      SelectGram P (h.main.col S.val) (SelectMain K g A S.val) := by
  let M := fun i => OccupSum P (h.main.col S.val i)
  have hm (i) : OccupQ P S.val * M i = M i :=
    (occup_q_fix hp S.val (h.main.col S.val i) (h.main.off S.val i)).1
  have hb := select_post_sum F M (OccupQ P S.val) _ he hm
  dsimp only [M] at hb ⊢
  exact hb

theorem select_junk (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (hlow : l < K/3)
    (A : Sx × Sx → Sq W)
    (hc : ∀ x ∈ countPairs univ (K/3) g, ∀ U : Sx, Commute (A x) (Occup P U))
    (hf : ∀ x ∈ countPairs univ (K/3) g, A x * OccupQ P x.2 = A x)
    (L : Ms → CPMap W O) (hl : ∀ S, (L S).krausSum * OccupQ P S.val =
      SelectMain K g A S.val * OccupQ P S.val)
    (T : ∀ J : Js, Is J → CPMap W O)
    (ht : ∀ J i, (T J i).krausSum * OccupQ P J.val =
      SelectTest K g b r A J.val i * OccupQ P J.val) :
    ∃ F : CPMap W O,
      ((∑ S : SlotSets m l, ∑ j, (SelectHead h P L hlow S j)ᴴ *
          SelectHead h P L hlow S j) + F.krausSum = 1) ∧
      ∀ k, (F.kraus k = 0 ∨ SelectPath h P L T (F.kraus k)) ∧
        F.kraus k * RareProj P m l = 0 := by
  obtain ⟨B,hB,hB'⟩ := select_drop hlow (fun S => h.main.n S.val)
    (fun S => (L S).krausLen)
    (fun S i j => (L S).kraus j * OccupSum P (h.main.col S.val i))
  obtain ⟨G,hG,hG'⟩ := select_test_post h hp A T ht
  obtain ⟨F,hF,hF'⟩ := select_union B G (m.choose K : ℝ)⁻¹ (by positivity)
  refine ⟨F,?_,fun k => ?_⟩
  · rw [hF,← add_assoc,hG]
    have he := hB.trans (sum_congr rfl fun S _ => select_front h hp A S (L S) (hl S))
    rw [select_group] at he
    refine Eq.trans (congrArg (· + _) he) ?_
    exact select_balance h hp ha A hc hf
  rcases hF' k with ⟨i,hi⟩ | ⟨i,hi⟩
  · rcases hB' i with hb | ⟨S,j,u,hb,hn⟩
    · exact ⟨Or.inl (hi.trans hb),by rw [hi,hb,Matrix.zero_mul]⟩
    refine ⟨Or.inr (Or.inl ⟨S,j,u,hi.trans hb⟩),?_⟩
    rw [hi,hb,Matrix.mul_assoc,select_low_rare h hp ha hlow,ite_eq_right hn,Matrix.mul_zero]
  obtain ⟨J,j,u,w,hw⟩ := hG' i
  refine ⟨Or.inr (Or.inr ⟨J,j,u,w,hi.trans (congrArg (Real.sqrt (m.choose K : ℝ)⁻¹ • ·) hw)⟩),?_⟩
  rw [hi,hw,Matrix.smul_mul,Matrix.mul_assoc,select_test_rare h hp ha (by omega),
    Matrix.mul_zero,smul_zero]

end NoncommutingTargetRates
