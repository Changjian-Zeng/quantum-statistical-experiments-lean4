import UnitSpectral

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I A : Type} [Fintype I] [LinearOrder I] [Fintype A] [DecidableEq A]
    {d n : ℕ} {X : I → Mat (Fin d)} {w : I → ℝ} {C : ℝ}
    {V : Matrix (Fin d) A ℂ} {v : A → ℝ} {g : A → I}

def SpectralList (X : I → Mat (Fin d)) (w : I → ℝ)
    (V : Matrix (Fin d) A ℂ) (g : A → I) (v : A → ℝ) : Prop :=
  grouped (Vᴴ * V) g ∧ (∀ a, 0 < v a) ∧ ∀ a,
    ((w (g a):ℂ) • X (g a)) *ᵥ (fun i => V i a) = (v a:ℂ) • (fun i => V i a)

omit [Fintype A] [LinearOrder I] in
theorem column_dominated (hx : ∀ i, IsQuantumState (X i)) (hw : prior w)
    (hl : SpectralList X w V g v) (a : A) (s : ℝ) :
    ∃ l : ℝ, v a ≤ l ∧
    (ZeroInterDuality.matPosRpow (X (g a)) s -
      ((l^s:ℝ):ℂ) • (unitColumn V a * (unitColumn V a)ᴴ)).PosSemidef := by
  have one : (unitColumn V a)ᴴ * unitColumn V a = 1 := by
    rw [unit_cross,hl.1 a a rfl,ite_eq_left rfl]
    ext x y
    simp
  have ne : (fun i => V i a) ≠ 0 := by
    intro h
    have z : unitColumn V a = 0 := by ext i j; exact congrFun h i
    rw [z,Matrix.mul_zero] at one
    exact zero_ne_one one
  obtain ⟨l,le,e⟩ := scalar_eigen ne (hw.1 _) (prior_at_most_one hw _) (hl.2.1 a) (hl.2.2 a)
  exact ⟨l,le,eigen_subprojection one (hx _).1 ((hl.2.1 a).trans_le le) e s⟩

omit [Fintype A] [LinearOrder I] in
theorem column_control (hx : ∀ i, IsQuantumState (X i)) (hw : prior w)
    (hl : SpectralList X w V g v) (a b : A) (ne : g a ≠ g b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    gramTerm (Vᴴ * V) v a b ≤ firstPower (X (g a)) (X (g b)) s := by
  obtain ⟨x,lx,hx'⟩ := column_dominated hx hw hl a s
  obtain ⟨y,ly,hy'⟩ := column_dominated hx hw hl b (1-s)
  have p := trace_sandwich_bound (posSemidef_self_mul_conjTranspose (unitColumn V a))
    (posSemidef_self_mul_conjTranspose (unitColumn V b))
    (raised_positive (hx (g b)).1.isHermitian (1-s))
    (Real.rpow_nonneg ((hl.2.1 a).le.trans lx) s) hx' hy'
  rw [unit_pair_trace] at p
  rw [gramTerm,cross,Matrix.sub_apply,Matrix.one_apply_ne (ne_of_apply_ne g ne),sub_zero]
  exact (mul_le_mul_of_nonneg_right (harmonic_comparison (hl.2.1 a) (hl.2.1 b) lx ly
    hs.1 hs.2) (sq_nonneg _)).trans p

theorem harmonic_control (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hb : pairBound hf C) {F : WordFold d n} (hF : HasMoment F) (hw : prior w)
    {U : Matrix (Fin F.size) A ℂ} (hl : SpectralList (foldedRows F X) w U g v) :
    gramSum (Uᴴ * U) v ≤ (Fintype.card A:ℝ)^2 * exp (-C*n) := by
  have u (p : A × A) : gramTerm (Uᴴ * U) v p.1 p.2 ≤ exp (-C*n) := by
    obtain ⟨a,b⟩ := p
    by_cases z : g a = g b
    · have e := hl.1 a b z
      simp [gramTerm,cross,e,Matrix.one_apply,(exp_pos _).le]
    obtain ⟨s,hs,t⟩ := sep_minimum (hf _) (hf _) (hd.ne z)
    obtain ⟨y,hy,bnd⟩ := hb _ _ z
    exact (column_control (folded_states F (fun i => (hf i).isQuantumState)) hw hl a b z hs).trans
      (folded_first_bound hf hF _ _ hs ((t y hy).trans bnd))
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun p _ => u p)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← sq] at tot
  unfold gramSum
  exact (div_le_div_of_nonneg_right tot (by norm_num : (0:ℝ) ≤ 2)).trans
    (div_le_self (by positivity) (by norm_num))

end MultipleDecisions
