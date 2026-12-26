import PairedTest
import FullChain
import WeightLog
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open CircleLimits

def scoreSet (G : L → Sq D) (x : D → ℂ) : Set (L → ℝ) :=
  {y | y = 0 ∨ ∃ n : ℕ, 0 < n ∧ ∃ q : (Fin n → D) → ℂ,
    0 < amplitude x n q ∧ y = fun i => log (component (G i) n q) - log (amplitude x n q)}

theorem score_positive {A : Sq D} (h : A.PosDef) {x : D → ℂ} {n : ℕ}
    {q : (Fin n → D) → ℂ} (ha : 0 < amplitude x n q) : 0 < component A n q := by
  have ne : q ≠ 0 := by
    intro e
    simp [amplitude,e] at ha
  exact (Complex.pos_iff.mp ((tensorPowerMat_posDef h n).dotProduct_mulVec_pos ne)).1

omit [Fintype L] in
theorem score_add {G : L → Sq D} (g : ∀ i, (G i).PosDef) (x : D → ℂ) :
    ∀ y ∈ scoreSet G x, ∀ z ∈ scoreSet G x, y+z ∈ scoreSet G x := by
  intro y hy z hz
  rcases hy with rfl|⟨m,hm,q,hq,rfl⟩
  · rwa [zero_add]
  rcases hz with rfl|⟨n,hn,r,hr,rfl⟩
  · rw [add_zero]; exact Or.inr ⟨m,hm,q,hq,rfl⟩
  obtain ⟨w,a,b⟩ := full_chain m n q r
  refine Or.inr ⟨m+n,by omega,w,by rw [a]; exact mul_pos hq hr,?_⟩
  funext i
  rw [Pi.add_apply,b _ (g i),a,Real.log_mul (score_positive (g i) hq).ne'
    (score_positive (g i) hr).ne',Real.log_mul hq.ne' hr.ne']
  ring

def shiftSet (p : L → ℝ) (S : Set (L × L → ℝ)) : Set (L × L → ℝ) :=
  {w | ∃ y ∈ S, ∃ t : L → ℝ, (∑ i, p i * t i) = 0 ∧
    w = fun k => y k + (t k.1 + t k.2)}

theorem shift_add (p : L → ℝ) {S : Set (L × L → ℝ)}
    (a : ∀ y ∈ S, ∀ z ∈ S, y+z ∈ S) :
    ∀ y ∈ shiftSet p S, ∀ z ∈ shiftSet p S, y+z ∈ shiftSet p S := by
  rintro _ ⟨y,hy,t,ht,rfl⟩ _ ⟨z,hz,s,hs,rfl⟩
  refine ⟨_,a y hy z hz,t+s,?_,?_⟩
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,ht,hs,zero_add]
  · funext i
    simp only [Pi.add_apply]
    ring

theorem shift_bound [Nonempty L] {p : L → ℝ} {G : L × L → Sq D} {x : D → ℂ}
    (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1) (g : ∀ k, (G k).PosDef)
    (b : PairedTest p G x) :
    ∀ w ∈ shiftSet p (scoreSet G x), ∃ k, -log 4 ≤ w k := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  rcases hy with rfl|⟨n,hn,q,hq,rfl⟩
  · obtain ⟨j,hj⟩ := Finite.exists_max t
    have m : 0 ≤ t j := by
      calc
        0 = ∑ i,p i * t i := ht.symm
        _ ≤ ∑ i,p i * t j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (nn i)
        _ = t j := by rw [← Finset.sum_mul,tot,one_mul]
    refine ⟨(j,j),?_⟩
    simp only [Pi.zero_apply]
    linarith only [m,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  let u (i : L) := t i / (n:ℝ)
  have hu : ∑ i, p i * u i = 0 := by
    simp only [u,← mul_div_assoc,← Finset.sum_div,ht,zero_div]
  have w : ∑ i : L × L, p i.1 * p i.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,tot,mul_one]
  have d := weight_log (fun i : L × L => p i.1 * p i.2)
    (fun i => (n:ℝ) * (u i.1 + u i.2)) (fun i => component (G i) n q)
    (fun i => mul_nonneg (nn _) (nn _)) w (fun i => score_positive (g i) hq) hq (b n hn q u hu)
  obtain ⟨i,hi⟩ := d
  have n0 : (n:ℝ) ≠ 0 := by positivity
  refine ⟨i,?_⟩
  simpa only [u,← add_div,mul_div_cancel₀ _ n0] using hi
end TargetForms
#print axioms TargetForms.scoreSet
#print axioms TargetForms.score_positive
#print axioms TargetForms.score_add
#print axioms TargetForms.shiftSet
#print axioms TargetForms.shift_add
#print axioms TargetForms.shift_bound
