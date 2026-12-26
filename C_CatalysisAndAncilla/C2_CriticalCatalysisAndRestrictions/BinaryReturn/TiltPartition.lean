import TiltGrid

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000

variable {K : Type} [Fintype K] {ρ : PartitionOfUnity K ℝ segment}
  {s h z b δ : ℝ} {i : K}

def oriented (s h : ℝ) := if s = 0 then max 0 h else if s = 1 then min 0 h else h

def Valid (s h z b t : ℝ) : Prop :=
  (t = 0 → 0 ≤ z) ∧ (t = 1 → z ≤ 0) ∧
  exp (t*z) < b * exp (s*h) ∧ exp ((t-1)*z) < b * exp ((s-1)*h)

theorem valid_open (s h z b : ℝ) : IsOpen {t | Valid s h z b t} := by
  have l : IsOpen {t : ℝ | t = 0 → 0 ≤ z} := by
    by_cases a : 0 ≤ z
    · simp [a]
    simp only [a,imp_false]
    exact (isClosed_singleton (X:=ℝ) (x:=0)).isOpen_compl
  have r : IsOpen {t : ℝ | t = 1 → z ≤ 0} := by
    by_cases a : z ≤ 0
    · simp [a]
    simp only [a,imp_false]
    exact (isClosed_singleton (X:=ℝ) (x:=1)).isOpen_compl
  exact l.inter (r.inter ((isOpen_lt (show Continuous fun t : ℝ => exp (t*z) by fun_prop)
    continuous_const).inter (isOpen_lt (show Continuous fun t : ℝ => exp ((t-1)*z) by fun_prop)
      continuous_const)))

theorem valid_self (s h : ℝ) (hb : 1 < b) : Valid s h (oriented s h) b s := by
  have a (x : ℝ) := lt_mul_of_one_lt_left (exp_pos x) hb
  by_cases e : s = 0
  · subst s
    refine ⟨fun _ => by simp [oriented],by simp,by simpa using a 0,?_⟩
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (show h ≤ oriented 0 h by simp [oriented]) (by norm_num))) (a _)
  by_cases f : s = 1
  · subst s
    refine ⟨by simp,fun _ => by simp [oriented],?_,by simpa using a 0⟩
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (show oriented 1 h ≤ h by simp [oriented]) zero_le_one)) (a _)
  simpa [Valid,oriented,e,f] using And.intro (a (s*h)) (a ((s-1)*h))

def wt (ρ : PartitionOfUnity K ℝ segment) (i : K) (n j : ℕ) :=
  ρ i (radial n j)

def pass (ρ : PartitionOfUnity K ℝ segment) (i : K) (n j : ℕ)
    (a s h z b δ : ℝ) :=
  wt ρ i n j * exp (changeLog a z n j) ≤
    (b * ρ i (after z n j) + δ) * exp ((s-a)*h)

omit [Fintype K] in
theorem near_pass {n j : ℕ → ℕ} {x : ℝ} (p : Sample n j x)
    (a : ℝ) (v : exp ((x-a)*z) ≤ b * exp ((s-a)*h)) (hd : 0 < δ) :
    ∀ᶠ k in atTop, pass ρ i (n k) (j k) a s h z b δ := by
  have c : Continuous (ρ i) := (ρ i).continuous
  have l := (c.continuousAt.tendsto.comp p.point).mul (change_limit p z a).rexp
  have r := (((c.continuousAt.tendsto.comp (after_limit p z)).const_mul b).add_const δ).mul_const
    (exp ((s-a)*h))
  apply (l.eventually_lt r _).mono
  · exact fun k e => e.le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left v (ρ.nonneg i x)) ?_
  rw [← mul_assoc,mul_comm (ρ i x)]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hd) (exp_pos _)

def routes (ρ : PartitionOfUnity K ℝ segment) (i : K) (s h z b δ : ℝ) (n : ℕ)
    (j : Fin (n+1)) :=
  wt ρ i n j.val ≠ 0 →
    (∃ k : Fin (n+1), jump z j k) ∧ pass ρ i n j.val 0 s h z b δ ∧
      pass ρ i n j.val 1 s h z b δ

omit [Fintype K] in
theorem open_routes (v : ∀ t ∈ tsupport (ρ i), Valid s h z b t) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ j, routes ρ i s h z b δ n j := by
  apply uniform
  intro n j x p
  by_cases a : x ∈ tsupport (ρ i)
  · obtain ⟨l,r,u,w⟩ := v x a
    have u' : exp ((x-0)*z) ≤ b * exp ((s-0)*h) := by simpa using u.le
    filter_upwards [inside p l r,near_pass (ρ:=ρ) (i:=i) p 0 u' hd,
      near_pass (ρ:=ρ) (i:=i) p 1 w.le hd] with k e f g
    exact fun _ => ⟨e,f,g⟩
  have h' := p.point.eventually ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds a)
  filter_upwards [h'] with k e
  exact fun d => False.elim (e (subset_tsupport _ d))

end AngleAssembly