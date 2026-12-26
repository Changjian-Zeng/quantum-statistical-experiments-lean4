import SpectralReturn

noncomputable section
namespace FlagDecision
open Real Matrix QuantumCommon LatticeReturn FlagCriteria.Radius AuxiliaryRadius Filter
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 1800000

def Growth {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (d : ℕ) : Prop :=
  ∃ c C : ℝ, ∃ b : ℕ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop,
      (∀ r : ℕ, ∀ K : Register r, available X Y d n K → c*√(n:ℝ) ≤ information K) ∧
      ∃ r ≤ b, ∃ w : Fin 2 → Fin r → ℝ, positiveRows w ∧
        fixedBlocks X Y (classicalRegister w) n (n-d) ∧
        -Real.log (∑ j, √(w 0 j * w 1 j)) < C*√(n:ℝ)

theorem growth {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {d : ℕ} {A R : ℝ}
    (h : SpectralReturn.Necessary X Y d A) (u : 0 < R)
    (b : classicalUpper X Y d R) : Growth X Y d := by
  have p := h.1
  have l := h.2.2.1 (A/8) (by linarith)
  obtain ⟨m,hb⟩ := b (R/2+1) (by linarith)
  exact ⟨A/8,R/2+1,m,by positivity,by positivity,l.and hb⟩

open LatticeReturn.Family

def FamilyResult (k : ℕ) : Prop :=
  ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
    let C := spread B a hb ha ha'
    Contact C base cost ∧ C.variance 0 = target k ∧
    (∀ d : ℕ, 1 ≤ d → d < k → GaussianRange.gain C base cost d) ∧
    PairUpper C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) ∧
    radiusLimit C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) ∧
    ∀ E : ℕ, 0 < E → Fintype.card (SpectralReturn.Space (E-1)) = 2^E ∧
      ∀ᶠ M : ℕ in atTop, SpectralReturn.Conclusions C base cost k (E-1) M ∧
        ∀ d : ℕ, 1 ≤ d → d < k →
          Growth (SpectralReturn.attach C (E-1) (1/(M:ℝ)))
            (SpectralReturn.attach base (E-1) (1/(M:ℝ))) d

theorem common_family (k : ℕ) (hk : 2 ≤ k) : FamilyResult k := by
  obtain ⟨B,a,hb,ha,ha',h,u,j,p,q⟩ := GaussianRange.concrete k hk
  refine ⟨B,a,hb,ha,ha',h,u,j,p,q,fun E he => ⟨?_,?_⟩⟩
  · rw [SpectralReturn.space_card,Nat.sub_add_cancel he]
  have v := SpectralReturn.conclusion h cost_pos cost_small k hk (by rw [base_var,u,target_eq]) (E-1)
  filter_upwards [v] with M t
  refine ⟨t,fun d hd dk => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := t
  obtain ⟨n,_,r,_,_,_,b⟩ := g d hd dk
  exact growth n r b
end FlagDecision
