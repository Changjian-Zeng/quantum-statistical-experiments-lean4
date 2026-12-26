import PatchMotion

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


variable {m : J → ℕ} {D : Chart J I} {r : ℝ}

def inputEffect (D : Chart J I) (m : J → ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i, (exp (-(m i:ℝ) * f t) • D.up i t + exp ((m i:ℝ) * f t) • D.down i t)

def enlarged (D : Chart J I) (m : J → ℕ) (f : ℝ → ℝ) (n j : ℕ) :=
  ∑ i, (ahead f n j (m i) • D.up i (parameter n (j + m i)) +
    prior f n j (m i) • D.down i (parameter n (j - m i)))

def Supported (D : Chart J I) :=
  ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ D.up i t ∧ 0 ≤ D.down i t

theorem enlarged_bound (h : Supported D) (m : J → ℕ) (f : ℝ → ℝ) (n j : ℕ) :
    0 ≤ enlarged D m f n j ∧
    capacity n m (weight f n) (D.sample n) j ≤ enlarged D m f n j := by
  have p (i : J) : 0 ≤ ahead f n j (m i) • D.up i (parameter n (j+m i)) :=
    smul_nonneg (exp_pos _).le (h i _ (position_mem _)).1
  have q (i : J) : 0 ≤ prior f n j (m i) • D.down i (parameter n (j-m i)) :=
    smul_nonneg (exp_pos _).le (h i _ (position_mem _)).2
  refine ⟨Finset.sum_nonneg fun i _ => add_nonneg (p i) (q i),?_⟩
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · split
    · rw [weight_next]
      exact le_rfl
    exact p i
  split
  · rw [weight_prev _ _ _ _ ‹_›]
    exact le_rfl
  exact q i

theorem Sample.cap_limit (s : Sample n j x) (hf : Continuous f) (hd : D.smooth)
    (m : J → ℕ) :
    Tendsto (fun k => enlarged D m f (n k) (j k)) atTop
      (𝓝 (inputEffect D m f (position x))) := by
  apply tendsto_finsetSum
  intro i _
  exact ((s.ahead_limit hf (m i)).smul ((hd i).1.continuousAt.tendsto.comp
    (s.plus (m i)))).add ((s.prior_limit hf (m i)).smul
      ((hd i).2.continuousAt.tendsto.comp (s.minus (m i))))

theorem small_order {T : Matrix I I ℂ} (p : T.IsHermitian) (q : ‖T‖ ≤ r) :
    T ≤ r • (1 : Matrix I I ℂ) := by
  have a : IsSelfAdjoint T := p
  have b := a.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at b
  exact b.trans (smul_le_smul_of_nonneg_right q zero_le_one)

theorem capacity_limit (hf : Continuous f) (hd : D.smooth)
    (p : Supported D) (hr : 0 < r)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 1, (r+r+r) • (1 : Matrix I I ℂ) ≤ 1 - inputEffect D m f t) :
    ∀ᶠ n in atTop, ∀ j ≤ n,
      (r+r) • (1 : Matrix I I ℂ) ≤ 1 - capacity n m (weight f n) (D.sample n) j := by
  suffices a : ∀ᶠ n in atTop, ∀ j : Fin (n+1),
      (r+r) • (1 : Matrix I I ℂ) ≤ 1 - capacity n m (weight f n) (D.sample n) j.val by
    filter_upwards [a] with n hn
    exact fun j hj => hn ⟨j,Nat.lt_succ_of_le hj⟩
  apply uniform
  intro n j x s
  let A := inputEffect D m f (position x)
  let B := fun k => enlarged D m f (n k) (j k)
  have t : Tendsto B atTop (𝓝 A) := s.cap_limit hf hd m
  have z : 0 ≤ A := le_of_tendsto_of_tendsto tendsto_const_nhds t
    (Eventually.of_forall fun k => (enlarged_bound p m f _ _).1)
  have g : Tendsto (fun k => ‖B k-A‖) atTop (𝓝 0) := by
    simpa using (t.sub_const A).norm
  filter_upwards [g.eventually (gt_mem_nhds hr)] with k hk
  have v : 0 ≤ B k := (enlarged_bound p m f _ _).1
  have u : B k - A ≤ r • (1 : Matrix I I ℂ) :=
    small_order (v.posSemidef.isHermitian.sub z.posSemidef.isHermitian) hk.le
  have l := bound (position x) (position_mem x)
  rw [add_smul,le_sub_iff_add_le,add_assoc] at l
  rw [le_sub_iff_add_le]
  exact (add_le_add_right ((enlarged_bound p m f _ _).2.trans
    (sub_le_iff_le_add.mp u)) _).trans l

end FlagSplice
