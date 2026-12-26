import GaussianTranslation
import SymmetricReturn

noncomputable section
namespace GaussianRange
open Set Real Filter Topology SymmetricReturn LatticeReturn
set_option maxHeartbeats 1600000

def feasible (u v B : ℝ) : Set ℝ :=
  {A | 0 ≤ A ∧ ∃ m : ℕ, ∃ P : Profile m, (∀ i, 0 < P.p i) ∧ P.bound A ∧ P.strict u v B}

def optimum (u v B : ℝ) := sInf (feasible u v B)

variable {u v B A : ℝ}

theorem feasible_exists (hu : 0 < u) (hv : u < v) (hB : 0 < B) :
    (feasible u v B).Nonempty := by
  obtain ⟨m,A,P,ha,p,y,s⟩ := finite_comparison hu hv hB
  exact ⟨A,ha.le,m,P,p,y,s⟩

theorem below (u v B : ℝ) : BddBelow (feasible u v B) :=
  ⟨0,fun _ h => h.1⟩

theorem optimum_nonneg (hu : 0 < u) (hv : u < v) (hB : 0 < B) :
    0 ≤ optimum u v B := le_csInf (feasible_exists hu hv hB) fun _ h => h.1

theorem from_band (hu : 0 < u) (hv : u < v) (B : ℝ) (ha : 0 ≤ A) :
    ∃ r : ℝ, Uniform r u v B A → A ∈ feasible u v B := by
  classical
  obtain ⟨R,hR,he⟩ := ends hu hv B
  refine ⟨A+R,?_⟩
  rintro ⟨S,w,hw,sw,wit⟩
  let T := S.filter fun i => 0 < w i
  have neg (x : ℝ) : ∑ i ∈ S, w i * kernel u v B (x-i) < 0 := by
    by_cases h : |x| ≤ A+R
    · exact wit ⟨x,abs_le.mp h⟩
    have hh (i : Band A) : kernel u v B (x-i) < 0 := by
      apply he
      have b := abs_add_le (x-(i:ℝ)) (i:ℝ)
      rw [sub_add_cancel] at b
      linarith [abs_le.mpr i.property]
    have e : ∃ i ∈ S, 0 < w i := by
      by_contra! bad
      linarith [Finset.sum_nonpos bad]
    obtain ⟨j,hj,p⟩ := e
    exact Finset.sum_neg' (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hh i).le)
      ⟨j,hj,mul_neg_of_pos_of_neg p (hh j)⟩
  let e := (Fintype.equivFin T).symm
  let p := fun i => w (e i)
  let y := fun i => ((e i).val : ℝ)
  have hp : ∀ i, 0 < p i := fun i => (Finset.mem_filter.mp (e i).property).2
  have hy : ∀ i, |y i| ≤ A := fun i => abs_le.mpr (e i).val.property
  have test (x : ℝ) : ∑ i, p i * difference u v B (x-y i) < 0 := by
    let f := fun i : Band A => w i * kernel u v B (x-i)
    change ∑ i, (fun j : T => f j.val) (e i) < 0
    rw [Equiv.sum_comp e (fun j : T => f j.val)]
    have r : ∑ j : T, f j.val = ∑ i ∈ T, f i := T.sum_attach f
    rw [r,Finset.sum_subset (show T ⊆ S from Finset.filter_subset _ _) ?_]
    · exact neg x
    intro i hi ht
    have q : w i = 0 := le_antisymm (not_lt.mp (fun p => ht
      (Finset.mem_filter.mpr ⟨hi,p⟩))) (hw i hi)
    simp [f,q]
  obtain ⟨P,hp',hb,hc⟩ := reflect_sum hp hy test
  exact ⟨ha,_,P,hp',hb,hc⟩

theorem split_radius (hu : 0 < u) (hv : u < v) (B : ℝ) (ha : 0 ≤ A)
    (h : A < optimum u v B) : ∃ r : ℝ, ¬ Uniform r u v B A := by
  obtain ⟨r,hr⟩ := from_band hu hv B ha
  exact ⟨r,fun g => h.not_ge (csInf_le (below _ _ _) (hr g))⟩

end GaussianRange
