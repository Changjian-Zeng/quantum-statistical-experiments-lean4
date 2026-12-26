import QuantumCommon.JdPhysical
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000
variable {I O D : Type} [Fintype I] [Fintype O] [Fintype D] [DecidableEq I]
  [DecidableEq O] [Nonempty O] [DecidableEq D]

omit [DecidableEq D] in
theorem jdTag_sum {H : Type} [AddCommMonoid H] (f : D × D → H)
    (hz : ∀ x y, x ≠ y → f (x,y) = 0) :
    ∑ e, f e = ∑ x, f (x,x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Fintype.sum_eq_single x fun y h => hz _ _ h.symm

/-- Matched tags have disjoint input endpoints. The output is charged
as an operator sum, without a separate global sum of edge weights. -/
theorem jdTag_match (A : Matrix I (Σ _ : Fin 2, D) ℂ) (p : Fin 2 → D → ℂ)
    (Y : Fin 2 → Sq O) (U : Fin 2 → D → O → ℂ)
    (ha : ∀ i, (columns A i)ᴴ * columns A i = 1)
    (hp : ∀ i x, 0 ≤ p i x)
    (hx : ∀ i, (columns A i * diagonal (p i) * (columns A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (ho : ∀ x y, x ≠ y → (Aᴴ*A) ⟨0,x⟩ ⟨1,y⟩ = 0)
    (hc : ∀ x, ‖(Aᴴ*A) ⟨0,x⟩ ⟨1,x⟩‖ ≤ ‖star (U 0 x) ⬝ᵥ U 1 x‖)
    (hb : ∀ i x, star (U i x) ⬝ᵥ U i x ≤ 1)
    (hz : ∀ i, (∑ x, p i x • vecProj (U i x)) ≤ Y i) :
    Exact (fun i => columns A i * diagonal (p i) * (columns A i)ᴴ) Y := by
  let V (i : Fin 2) (e : D × D) := if e.1 = e.2 then U i e.1 else 0
  have he (i : Fin 2) (x : D) : jdRepairEnd (fun _ => D) i (x,x) = x := by
    fin_cases i <;> rfl
  refine jdRepair_edge (δ := fun _ => D) A p Y V ha hp hx hy ?_ ?_ ?_
  · rintro ⟨x,y⟩
    by_cases h : x = y
    · subst y
      simpa only [V,ite_true] using hc x
    · rw [ho x y h,norm_zero]
      exact norm_nonneg _
  · intro i x
    rw [jdTag_sum]
    · simpa [he,V] using hb i x
    · intro a b h
      simp [V,h]
  · intro i
    rw [jdTag_sum]
    · simpa [he,V] using hz i
    · intro a b h
      have hh : vecProj (0 : O → ℂ) = 0 := by ext; simp [vecProj_apply]
      simp [V,h,hh]

def jdTagShare (p q : ℝ) : ℝ := if p = 0 then 1 else min 1 (q/p)

theorem jdTag_share {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ jdTagShare p q ∧ jdTagShare p q ≤ 1 ∧ p*jdTagShare p q ≤ q := by
  by_cases h : p = 0
  · simpa [jdTagShare,h] using hq
  have ht := lt_of_le_of_ne hp (Ne.symm h)
  rw [jdTagShare,ite_eq_right h]
  refine ⟨le_min zero_le_one (div_nonneg hq hp),min_le_left _ _,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ ht).mp (min_le_right _ _)

theorem jdTag_pure (A : Matrix I (Σ _ : Fin 2, D) ℂ)
    (p q : Fin 2 → D → ℝ) (Y : Fin 2 → Sq O) (V : Fin 2 → D → O → ℂ)
    (ha : ∀ i, (columns A i)ᴴ * columns A i = 1)
    (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i x, 0 ≤ q i x)
    (hx : ∀ i, (columns A i * diagonal (fun x => (p i x:ℂ)) * (columns A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (ho : ∀ x y, x ≠ y → (Aᴴ*A) ⟨0,x⟩ ⟨1,y⟩ = 0)
    (hb : ∀ i x, star (V i x) ⬝ᵥ V i x = 1)
    (hz : ∀ i, (∑ x, (q i x:ℂ) • vecProj (V i x)) ≤ Y i)
    (hc : ∀ x, ‖(Aᴴ*A) ⟨0,x⟩ ⟨1,x⟩‖ ≤
      Real.sqrt (jdTagShare (p 0 x) (q 0 x)) * Real.sqrt (jdTagShare (p 1 x) (q 1 x)) *
      ‖star (V 0 x) ⬝ᵥ V 1 x‖) :
    Exact (fun i => columns A i * diagonal (fun x => (p i x:ℂ)) * (columns A i)ᴴ) Y := by
  let t i x := jdTagShare (p i x) (q i x)
  have ht i x : 0 ≤ t i x ∧ t i x ≤ 1 ∧ p i x*t i x ≤ q i x :=
    jdTag_share (hp i x) (hq i x)
  refine jdTag_match A (fun i x => (p i x:ℂ)) Y
    (fun i x => (Real.sqrt (t i x):ℂ) • V i x)
    ha (fun i x => by exact_mod_cast hp i x) hx hy ho ?_ ?_ ?_
  · intro x
    rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      norm_mul,norm_mul,norm_star,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hc x
  · intro i x
    rw [jdRepair_scaleDot _ _ (ht i x).1,hb,mul_one]
    exact_mod_cast (ht i x).2.1
  · intro i
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hz i)
    rw [jdRepair_scaleProj _ (ht i x).1,smul_smul,← Complex.ofReal_mul]
    apply sub_nonneg.mp
    rw [← sub_smul]
    exact ((vecProj_posSemidef _).smul
      (sub_nonneg.mpr (by exact_mod_cast (ht i x).2.2))).nonneg


variable {H G : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]

def JdTagged (Z : Fin 2 → Sq H) (B : Fin 2 → Sq G) : Prop :=
  ∃ (I O D : Type) (_ : Fintype I) (_ : Fintype O) (_ : Fintype D)
    (_ : DecidableEq I) (_ : DecidableEq O) (_ : Nonempty O) (_ : DecidableEq D)
    (A : Matrix I (Σ _ : Fin 2, D) ℂ) (p q : Fin 2 → D → ℝ)
    (Y : Fin 2 → Sq O) (V : Fin 2 → D → O → ℂ),
    Exact Z (fun i => columns A i * diagonal (fun x => (p i x:ℂ)) * (columns A i)ᴴ) ∧
    Exact Y B ∧ (∀ i, IsQuantumState (Y i)) ∧
    (∀ i, (columns A i)ᴴ * columns A i = 1) ∧
    (∀ i x, 0 ≤ p i x) ∧ (∀ i x, 0 ≤ q i x) ∧
    (∀ x y, x ≠ y → (Aᴴ*A) ⟨0,x⟩ ⟨1,y⟩ = 0) ∧
    (∀ i x, star (V i x) ⬝ᵥ V i x = 1) ∧
    (∀ i, (∑ x, (q i x:ℂ) • vecProj (V i x)) ≤ Y i) ∧
    ∀ x, ‖(Aᴴ*A) ⟨0,x⟩ ⟨1,x⟩‖ ≤
      Real.sqrt (jdTagShare (p 0 x) (q 0 x)) * Real.sqrt (jdTagShare (p 1 x) (q 1 x)) *
      ‖star (V 0 x) ⬝ᵥ V 1 x‖

theorem jdTagged_exact {Z : Fin 2 → Sq H} {B : Fin 2 → Sq G}
    (hx : ∀ i, (Z i).trace = 1) (h : JdTagged Z B) : Exact Z B := by
  obtain ⟨I,O,D,_,_,_,_,_,_,_,A,p,q,Y,V,hpre,hpost,hy,ha,hp,hq,ho,hb,hz,hc⟩ := h
  refine exact_trans hpre (exact_trans (jdTag_pure A p q Y V ha hp hq ?_ hy ho hb hz hc) hpost)
  obtain ⟨T,hT⟩ := hpre
  exact fun i => (congrArg Matrix.trace (hT i).symm).trans ((T.apply_trace _).trans (hx i))

open scoped Kronecker
theorem jdTagged_supply {Z : Fin 2 → Sq H} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq I}
    {n v : ℕ} (hx : ∀ i, IsQuantumState (Z i)) (hr : ∀ i, IsQuantumState (R i))
    (h : ∀ t : ℕ, 0 < t → ∃ P M : ℕ, 0 < M ∧ t*M ≤ P ∧
      JdTagged (fun i => fcBlock R M i ⊗ₖ fcBlock Z (P*n) i) (fcBlock Y (P*v))) :
    JdSupply Z R Y n v := by
  apply (jdSupply_cofinal (fun i => (hr i).2)).mpr
  intro t ht
  obtain ⟨P,M,hm,hp,hs⟩ := h t ht
  refine ⟨P,M,hm,hp,jdTagged_exact ?_ hs⟩
  intro i
  rw [trace_kronecker,(fcBlock_state hr M i).2,(fcBlock_state hx _ i).2,one_mul]

open Real
theorem jdTagged_rate {Z : Fin 2 → Sq H} {Y : Fin 2 → Sq G}
    {a ρ K c L r : ℝ} {N d : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hρ : 0 ≤ ρ) (hu : ρ < 1)
    (hd : (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ))
    (hk : 1 ≤ K) (hc : 1 ≤ c) (hl : 1 ≤ L) (hr : 0 ≤ r) (ht : r*(a*N+log c) < a*N)
    (hw : ∀ m : ℕ, ∃ l : ℕ, m ≤ l ∧
      JdRaw Z Y N (4^l) (4^l*N) ρ K (L*c^(4^l)) ∧
      let R := fun i => vecProj (jdGramRays ((1+ρ)/2) i)
      ∀ n : ℕ, 4^l*N < n → ∀ t : ℕ, 0 < t → ∃ P M : ℕ, 0 < M ∧ t*M ≤ P ∧
        JdTagged (fun i => fcBlock R M i ⊗ₖ fcBlock Z (P*n) i) (fcBlock Y (P*(4^l*N)))) :
    EventuallyFloor (plainBlocks Z Y) r := by
  have hz := (jdGram_rays hρ hu).1
  refine jdFourth_rate (d := d) (K := 9*(K+1)) hx hy hz ha h hl hc (by linarith) hr ht ?_
  intro m
  obtain ⟨l,hml,hg,hp⟩ := hw m
  refine ⟨l,hml,?_,fun n hn => jdTagged_supply hx (fun i => jdGram_ray_state (hz i)) (hp n hn)⟩
  rw [mul_comm (L*c^(4^l))]
  exact jdRaw_compressed hρ hu hk (by positivity) le_rfl hd hg


theorem jdTag_half {M K : ℝ} (hm : 0 < M) (hk : 0 < K) (x u : ℝ) :
    sqrt (jdTagShare (exp (-M*x)/K) (exp (-M*u)/K)) =
      exp (-M * max (u-x) 0 / 2) := by
  have ht : jdTagShare (exp (-M*x)/K) (exp (-M*u)/K) = exp (-M * max (u-x) 0) := by
    rw [jdTagShare,ite_eq_right (by positivity),div_div_div_cancel_right₀ hk.ne',← exp_sub]
    rcases le_total (u-x) 0 with h|h
    · rw [max_eq_right h,mul_zero,exp_zero,min_eq_left]
      rw [one_le_exp_iff]
      nlinarith
    · rw [max_eq_left h,min_eq_right]
      · congr 1; ring
      · rw [exp_le_one_iff]
        nlinarith
  rw [ht, ← Real.sqrt_sq (exp_pos (-M * max (u-x) 0 / 2)).le,← exp_nat_mul]
  norm_num
  ring_nf

theorem jdTag_log {M K : ℝ} (hm : 0 < M) (hk : 0 < K)
    (x y u v z g : ℝ) :
    K*exp (-M*g/2) ≤
      sqrt (jdTagShare (exp (-M*x)/K) (exp (-M*u)/K)) *
      sqrt (jdTagShare (exp (-M*y)/K) (exp (-M*v)/K)) * exp (-M*z/2) ↔
      z + max (u-x) 0 + max (v-y) 0 + 2*log K/M ≤ g := by
  rw [jdTag_half hm hk,jdTag_half hm hk,
    ← exp_add,← exp_add,← exp_log hk,← exp_add,exp_le_exp,log_exp]
  have he : ∀ w : ℝ, w + 2*log K/M ≤ g ↔ 2*log K ≤ (g-w)*M := by
    intro w
    rw [← div_le_iff₀ hm]
    constructor <;> intro h <;> linarith
  rw [he]
  constructor <;> intro h <;> linarith only [h]
end QuantumCommon
