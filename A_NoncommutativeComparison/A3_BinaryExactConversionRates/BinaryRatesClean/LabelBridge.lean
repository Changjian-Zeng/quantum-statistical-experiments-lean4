import RealTest
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D L : Type} [Fintype D] [Fintype L] {δ : ℝ}

def ShiftTest (f : ℝ → ℝ) (x : D → ℝ) (y : L → ℝ) (δ : ℝ) : Prop :=
  ∀ b, ∃ s ∈ Set.Icc (-1:ℝ) 1, ∃ a d : ℝ, 0 ≤ d ∧
    (∀ j, f (b+y j) ≤ a+d*moment s (y j)) ∧
    (∀ i, a+d*moment s (x i) ≤ f (b+δ+x i))

omit [Fintype D] [Fintype L] in
theorem restrict_test {f : ℝ → ℝ} {a K : ℝ} {x : D → ℝ} {y : L → ℝ}
    (hs : Grid15.Test f a K δ) (hx : ∀ i, x i ∈ Set.Icc a (a+K))
    (hy : ∀ j, y j ∈ Set.Icc a (a+K)) : ShiftTest f x y δ := by
  intro b
  obtain ⟨s,hu,c,d,hd,h⟩ := hs b
  exact ⟨s,hu,c,d,hd,fun j => (h _ (hy j)).1,fun i => (h _ (hx i)).2⟩

theorem finite_test (x : D → ℝ) (y : L → ℝ) (hδ : 0 < δ) :
    ∃ (f : ℝ → ℝ) (R : ℝ), 0 ≤ R ∧ ShiftTest f x y δ ∧
      (∀ b, logistic (b-R) ≤ f b) ∧ (∀ b, f b ≤ logistic (b+R)) := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => |x i|)).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => |y j|)).bddAbove
  let C := max 0 (max a b)
  have cp : 0 ≤ C := le_max_left _ _
  obtain ⟨f,R,r,h,lo,hi⟩ := envelope (-C) (2*C) (by positivity) hδ
  refine ⟨f,R,r,restrict_test h ?_ ?_,lo,hi⟩
  · intro i
    rw [show -C+2*C=C by ring]
    exact abs_le.mp ((ha (Set.mem_range_self i)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · intro j
    rw [show -C+2*C=C by ring]
    exact abs_le.mp ((hb (Set.mem_range_self j)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

variable {I H G : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype G] [DecidableEq G]

theorem logistic_all {P : D → Sq I} {Q : L → Sq I} {x : D → ℝ} {y : L → ℝ}
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    (hn : ∑ i, P i = 1) (hm : ∑ j, Q j = 1)
    (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 → mean Q y (moment s) 0 ≤ mean P x (moment s) 0)
    (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (n : ℕ) (b : ℝ),
      word Q y logistic n b ≤ word P x logistic n (b+n*δ+2*R) := by
  obtain ⟨_,R,r,hs,lo,hi⟩ := finite_test x y hδ
  exact ⟨R,r,logistic_test hp hq hn hm h hs lo hi⟩

theorem columns_all {A : Sq H} {B : Sq G} {J : Matrix H I ℂ} {V : Matrix G I ℂ}
    {v : D → ℝ} {w : L → ℝ} {E : D → Sq H} {T : L → Sq G} {t : ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : AtSpectrum A v E) (k : AtSpectrum B w T)
    (he : ∑ j, E j = 1) (hf : ∑ j, T j = 1) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    (hm : ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 →
      mean (effect V T) (label w t) (moment s) 0 ≤
        mean (effect J E) (label v 0) (moment s) 0) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ,
      ∃ K : Matrix (Fin n → G) (Fin n → H) ℂ, K * rect J n = rect V n ∧
      (1 - K*Kᴴ).PosSemidef ∧
      (exp (n*δ+2*R+n*t) • tensorPowerMat B n - K*tensorPowerMat A n*Kᴴ).PosSemidef := by
  obtain ⟨_,R,r,hs,lo,hi⟩ := finite_test (label v 0) (label w t) hδ
  exact ⟨R,r,from_moments ha hb h k he hf hj hv hm hs lo hi⟩

end WindowBridge
#print axioms WindowBridge.ShiftTest
#print axioms WindowBridge.restrict_test
#print axioms WindowBridge.finite_test
#print axioms WindowBridge.logistic_all
#print axioms WindowBridge.columns_all
