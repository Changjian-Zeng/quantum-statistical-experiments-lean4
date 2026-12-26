import FractionalOrder
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

def nodes (h : ℝ) : Set ℝ :=
  {q | ∃ k : ℕ, q = h*(1+h)^k ∧ q < 1}

theorem finite_nodes {h : ℝ} (hp : 0 < h) : (nodes h).Finite := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/h) (show 1 < 1+h by linarith)
  apply ((Set.finite_Iio m).image (fun k : ℕ => h*(1+h)^k)).subset
  rintro q ⟨k,rfl,hk⟩
  refine ⟨k,?_,rfl⟩
  change k < m
  by_contra! e
  have := (div_lt_iff₀ hp).mp (hm.trans_le (pow_le_pow_right₀ (by linarith) e))
  linarith

theorem node_below {h s : ℝ} (hp : 0 < h) (hu : h < 1) (hs : h ≤ s) (hl : s ≤ 1) :
    ∃ q ∈ nodes h, 0 < q ∧ q ≤ s ∧ s-q ≤ h*s := by
  have ex : ∃ n : ℕ, s ≤ h*(1+h)^(n+1) := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (s/h) (show 1 < 1+h by linarith)
    refine ⟨m,?_⟩
    rw [mul_comm]
    exact ((div_lt_iff₀ hp).mp (hm.trans_le (pow_le_pow_right₀ (by linarith)
      (Nat.le_succ m)))).le
  let n := Nat.find ex
  have lo : h*(1+h)^n ≤ s ∧ h*(1+h)^n < 1 := by
    by_cases e : n = 0
    · simpa [e] using And.intro hs hu
    have lt : h*(1+h)^n < s := by
      have a : ¬ s ≤ h*(1+h)^(n-1+1) := Nat.find_min ex (show n-1 < n by omega)
      rwa [Nat.sub_add_cancel (by omega), not_le] at a
    exact ⟨lt.le,lt.trans_le hl⟩
  have hi : s ≤ h*(1+h)^(n+1) := Nat.find_spec ex
  rw [pow_succ,← mul_assoc] at hi
  exact ⟨_,⟨n,rfl,lo.2⟩,by positivity,lo.1,by nlinarith [lo.1]⟩

variable {I U L : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype L]
    {P : U → Sq I} {Q : L → Sq I} {x : U → ℝ} {y : L → ℝ} {h s D : ℝ}

def expo (P : U → Sq I) (x : U → ℝ) (s : ℝ) := binEval P (fun i => exp (s*x i))

def Both (P : U → Sq I) (Q : L → Sq I) (x : U → ℝ) (y : L → ℝ) (s : ℝ) : Prop :=
  expo Q y s ≤ expo P x s ∧ expo P x (-s) ≤ expo Q y (-s)

omit [DecidableEq I] in
theorem expo_mono {a b : ℝ} {u v : U → ℝ} (p : ∀ i, 0 ≤ P i)
    (e : ∀ i, a*u i ≤ b*v i) : expo P u a ≤ expo P v b :=
  Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (exp_le_exp.mpr (e i)) (p i)

omit [DecidableEq I] in
theorem outer_mesh (hp : 0 < h) (hu : h < 1)
    (p : ∀ i, 0 ≤ P i) (q : ∀ j, 0 ≤ Q j) (px : ∀ i, 0 ≤ x i)
    (yd : ∀ j, h*y j ≤ D) (dp : 0 ≤ D)
    (mesh : ∀ z ∈ nodes h, Both P Q x y z) (hs : h ≤ s) (hl : s ≤ 1) :
    Both P Q x (fun j => y j-D) s := by
  obtain ⟨w,hw,_,ws,sw⟩ := node_below hp hu hs hl
  have a (i : U) := mul_le_mul_of_nonneg_right ws (px i)
  have b (j : L) : s*(y j-D) ≤ w*y j := by
    rcases le_total 0 (y j) with e|e
    · linarith only [mul_le_mul_of_nonneg_right sw e,
        mul_le_mul_of_nonneg_left (yd j) (hp.le.trans hs)]
    · linarith only [mul_le_mul_of_nonpos_right ws e,mul_nonneg (hp.le.trans hs) dp]
  exact ⟨(expo_mono q b).trans ((mesh w hw).1.trans (expo_mono p a)),
    (expo_mono p (a := -s) (b := -w) (u := x) (v := x) fun i => by linarith [a i]).trans
      ((mesh w hw).2.trans (expo_mono q fun j => by linarith [b j]))⟩

end WindowBridge
#print axioms WindowBridge.nodes
#print axioms WindowBridge.finite_nodes
#print axioms WindowBridge.node_below
#print axioms WindowBridge.expo
#print axioms WindowBridge.Both
#print axioms WindowBridge.expo_mono
#print axioms WindowBridge.outer_mesh
