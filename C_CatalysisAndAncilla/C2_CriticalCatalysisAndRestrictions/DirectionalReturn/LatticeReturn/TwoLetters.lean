import LatticeReturn.ReturnPhysical
import LatticeReturn.FamilyContact

noncomputable section
namespace LatticeReturn
open Real Filter Topology AuxiliaryRadius FlagCriteria.Radius QuantumCommon Matrix BlockDiagMemory
open scoped Kronecker

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ)

def PairUpper (d : ℕ) (A : ℝ) : Prop :=
  ∀ b : ℝ, A/2 < b → ∃ r : ℝ, A < r ∧ r/2 < b ∧
    ∀ᶠ n : ℕ in atTop,
      available X Y d n (classicalRegister (weights r n)) ∧
      information (classicalRegister (weights r n)) < b * √(n:ℝ)

theorem pair_to_classical {d : ℕ} {A : ℝ} (p : PairUpper X Y d A) :
    classicalUpper X Y d A := by
  intro b hb
  obtain ⟨r,_,_,hr⟩ := p b hb
  refine ⟨2,?_⟩
  filter_upwards [hr] with n hn
  exact ⟨2,le_rfl,weights r n,rows r n,hn.1.2,
    (classical_information (rows r n)).symm.trans_lt hn.2⟩

theorem pair_upper {u v A B : ℝ} {d : ℕ} (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (size : A^2 < u*v/(u+v)) (h : exponent u v A = B)
    (ok : Implemented X Y d u v B) : PairUpper X Y d A := by
  intro b hb
  obtain ⟨r,l,s,t,_,cmp⟩ := strict_pair hu hv ha size h b hb
  have rp := ha.trans_lt l
  have top : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨r,l,s,?_⟩
  filter_upwards [ok r rp t cmp,top.eventually (eventually_gt_atTop ((log 2+1/4)/(b-r/2)))]
    with n hK hn
  refine ⟨⟨classical_pair (rows r n),hK⟩,?_⟩
  linarith only [(div_lt_iff₀ (sub_pos.mpr s)).mp hn,(abs_le.mp (rounded_reading rp.le n)).2]

theorem one_pair {u v J : ℝ} (hu : 0 < u) (hv : u < v) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k) (level : log (sqrt (v/u)) = J*((k:ℝ)-1/2))
    (ok : Implemented X Y (k-1) u v (((k:ℝ)-1)*J)) :
    PairUpper X Y (k-1) (radius u v J) := by
  obtain ⟨sz,_⟩ := one_gain hu hv hj hs k hk level
  have h : exponent u v (radius u v J) = ((k:ℝ)-1)*J := by
    have g := sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)
    rw [log_sqrt (div_nonneg (hu.trans hv).le hu.le),log_div (hu.trans hv).ne' hu.ne'] at level
    rw [exponent,radius,sq_sqrt (div_pos hj g).le,mul_div_cancel₀ _ g.ne']
    linarith
  exact pair_upper X Y hu hv (sqrt_nonneg _) sz h ok

theorem upper_iff_limit {A : ℝ} {d : ℕ} (p : PairUpper X Y d A) :
    radiusLimit X Y d A ↔ lowerCuts X Y d A := by
  rw [FlagCriteria.Radius.radius_iff]
  exact and_iff_left (classical_suffices X Y d (pair_to_classical X Y p))

end LatticeReturn
