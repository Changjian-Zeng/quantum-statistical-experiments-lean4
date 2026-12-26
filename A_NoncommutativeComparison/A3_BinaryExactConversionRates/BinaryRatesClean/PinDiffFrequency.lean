import PinDiffDiagonal

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

open CongruentForms

theorem diff_word_weight (m : I → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (x y : Fin n → I) (c : ℝ),
      (∀ i, (wordType x i : ℝ) ≤ wordType y i + c) →
        (∏ i, m i ^ wordType x i) ≤ exp (D*c) * ∏ i, m i ^ wordType y i := by
  let C := ∑ i, |log (m i)|
  let d := fun i => log (m i) + C
  have a (i : I) : 0 ≤ d i := by
    have g : |log (m i)| ≤ C := Finset.single_le_sum
      (f:=fun i => |log (m i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    unfold d
    linarith [neg_le_abs (log (m i))]
  refine ⟨∑ i, d i,Finset.sum_nonneg fun i _ => a i,?_⟩
  intro n x y c le
  have z (x : Fin n → I) :
      (∑ i, d i * (wordType x i : ℝ)) = log (∏ i, m i ^ wordType x i) + C*n := by
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (hm i).ne')]
    simp only [d,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum,word_type_sum,
      Real.log_pow]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (le i) (a i)
  simp only [mul_add,Finset.sum_add_distrib,z,← Finset.sum_mul] at h
  have pos (x : Fin n → I) : 0 < ∏ i, m i ^ wordType x i :=
    Finset.prod_pos fun i _ => pow_pos (hm i) _
  rw [← Real.log_le_log_iff (pos _) (mul_pos (exp_pos _) (pos y)),
    log_mul (exp_pos _).ne' (pos _).ne',log_exp]
  linarith only [h]

theorem diff_frequency_single (hp : H.PosDef) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t δ : ℝ} {n : ℕ}, D*δ ≤ t →
      (Fintype.card ↥(typeSet I n) : ℝ) ≤ exp (t*n) →
      ∀ {E : Type} [Fintype E] (G : E → Sq (Fin n → I)), DiffFrequency G (δ*n) →
        DiffSlice (tensorPowerMat H n) G (t*n) := by
  let V : Sq I := hp.1.eigenvectorUnitary
  let m := hp.1.eigenvalues
  have pm : ∀ i, 0 < m i := hp.eigenvalues_pos
  have l : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have h : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have e : H = V * diagonal (fun i => (m i:ℂ)) * Vᴴ := hp.1.spectral_theorem
  obtain ⟨D,d,u⟩ := diff_word_weight m pm
  refine ⟨D,d,?_⟩
  intro t δ n bound count E _ G g
  let R := tensorPowerMat V n
  have l' : Rᴴ * R = 1 := by
    rw [show R = _ from rfl,tensorPowerMat_conjTranspose,tensorPowerMat_mul,l,diff_one]
  have h' : R * Rᴴ = 1 := mul_eq_one_comm.mp l'
  let f := fun a : ↥(typeSet I n) => ∏ i, m i ^ a.val i
  have p (a : ↥(typeSet I n)) : 0 < f a := Finset.prod_pos fun i _ => pow_pos (pm _) _
  have eq : tensorPowerMat H n = R * diagonal (fun i => (f (diffType i):ℂ)) * Rᴴ := by
    rw [e,show R = _ from rfl,tensorPowerMat_conjTranspose,← diff_word_diag,
      tensorPowerMat_mul,tensorPowerMat_mul]
  refine diff_grouped l' h' diffType f eq G count p ?_
  intro x y j bad
  have z : ∃ i, (wordType y i : ℝ) + δ*n < wordType x i := by
    by_contra! b
    have v := u n x y (δ*n) b
    have w := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) n)
    rw [mul_assoc] at w
    exact bad.not_ge (v.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr w)
      (p (diffType y)).le))
  obtain ⟨i,k⟩ := z
  have q := g Vᴴ (by rw [conjTranspose_conjTranspose,h]) j x y i k
  rwa [← tensorPowerMat_conjTranspose,conjTranspose_conjTranspose] at q

theorem diff_frequency [Finite L] (Y : Packet (Option L)) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ t ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {E : Type} [Fintype E] (G : E → Sq (Fin n → Y.D)), DiffFrequency G (δ*n) →
        ∀ i, DiffSlice (tensorPowerMat (Y.val (some i)) n) G (t*n) := by
  choose D _ h using fun i => diff_frequency_single (Y.hp (some i))
  have f (i : L) : ∀ᶠ a : ℝ in atTop, D i / t ≤ a := eventually_ge_atTop _
  obtain ⟨a,p,q⟩ := ((eventually_ge_atTop t⁻¹).and (eventually_all.mpr f)).exists
  have ha := (inv_pos.mpr ht).trans_le p
  have b : a⁻¹ ≤ t := by simpa using one_div_le_one_div_of_le (inv_pos.mpr ht) p
  refine ⟨a⁻¹,inv_pos.mpr ha,b,?_⟩
  filter_upwards [diff_type_count Y.D ht] with n hn
  intro E _ G hg i
  have l : D i * a⁻¹ ≤ t := by
    rw [← div_eq_mul_inv,div_le_iff₀ ha,mul_comm]
    exact (div_le_iff₀ ht).mp (q i)
  exact h i l hn G hg

end PinnedRates
#print axioms PinnedRates.diff_word_weight
#print axioms PinnedRates.diff_frequency_single
#print axioms PinnedRates.diff_frequency