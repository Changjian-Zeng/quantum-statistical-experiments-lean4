import arc.UsePower
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ}
open scoped Matrix.Norms.Frobenius

/-- Nonnegative diagonal data from a varying basis, with no ordering convention. -/
def regDiag (U X : Space d) (j : Fin d) : ℝ :=
  max ((Uᴴ * X * U) j j).re 0

def regPower (h : ℝ) (U X : Space d) : Space d :=
  U * diagonal (fun i => ((regDiag U X i ^ h : ℝ) : ℂ)) * Uᴴ

theorem reg_power_cont {h : ℝ} (ph : 0 < h) :
    Continuous (fun t : Space d × Space d => regPower h t.1 t.2) := by
  unfold regPower
  apply Continuous.matrix_mul _ continuous_fst.matrix_conjTranspose
  apply Continuous.matrix_mul continuous_fst
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  unfold regDiag
  apply Complex.continuous_ofReal.comp
  apply (Real.continuous_rpow_const ph.le).comp
  exact (Complex.continuous_re.comp
    (((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).matrix_mul
        continuous_fst).matrix_elem i i)).max continuous_const

theorem reg_power_basis {X U : Space d} (px : X.PosSemidef)
    (u : Uᴴ * U = 1) (v : U * Uᴴ = 1)
    (e : X = U * diagonal (fun i => (regDiag U X i : ℂ)) * Uᴴ)
    {h : ℝ} (ph : 0 < h) : matPosRpow X h = regPower h U X := by
  rw [matPosRpow_eq_of_unitary_diag px.isHermitian u v _ e,regPower]
  congr 3
  funext i
  rcases (show 0 ≤ regDiag U X i from le_max_right _ _).eq_or_lt with l|l
  · rw [← l,ite_eq_right (lt_irrefl _),Real.zero_rpow ph.ne']
  rw [ite_eq_left l]

theorem reg_basis {X : Space d} (px : X.PosSemidef) :
    let U : Space d := px.isHermitian.eigenvectorUnitary
    X = U * diagonal (fun i => (regDiag U X i : ℂ)) * Uᴴ := by
  let U : Space d := px.isHermitian.eigenvectorUnitary
  have u : Uᴴ * U = 1 := unitary_conjTranspose_mul px.isHermitian.eigenvectorUnitary
  have m : Uᴴ * X * U = diagonal (fun i => (px.isHermitian.eigenvalues i : ℂ)) := by
    calc
      _ = Uᴴ * (U * diagonal (fun i => (px.isHermitian.eigenvalues i : ℂ)) * Uᴴ) * U := by
        exact congrArg (fun Z => Uᴴ * Z * U) (isHermitian_spectral_eq px.isHermitian)
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul,Matrix.mul_assoc,
        u,Matrix.mul_one]
  have a (i) : regDiag U X i = px.isHermitian.eigenvalues i := by
    rw [regDiag,m,diagonal_apply_eq,Complex.ofReal_re,max_eq_left (px.eigenvalues_nonneg i)]
  change X = U * diagonal (fun i => (regDiag U X i : ℂ)) * Uᴴ
  simp only [a]
  exact isHermitian_spectral_eq px.isHermitian

theorem reg_basis_bound (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U.val : Space d) ∈ Metric.closedBall (0 : Space d) (Real.sqrt d) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [← frobenius_square,sq,unitary_conjTranspose_mul,trace_one]
  simp

theorem reg_power_lim {u : ℕ → Space d} {X : Space d}
    (pu : ∀ i, (u i).PosSemidef) (px : X.PosSemidef)
    (lu : Tendsto u atTop (𝓝 X)) {h : ℝ} (ph : 0 < h) :
    Tendsto (fun i => matPosRpow (u i) h) atTop (𝓝 (matPosRpow X h)) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  by_contra fail
  choose φ m bad using frequently_atTop.mp (not_eventually.mp fail)
  have lm : Tendsto φ atTop atTop := tendsto_atTop_mono m tendsto_id
  let V (i : ℕ) : Space d := (pu (φ i)).isHermitian.eigenvectorUnitary
  have l (i : ℕ) : (V i)ᴴ * V i = 1 := unitary_conjTranspose_mul _
  have r (i : ℕ) : V i * (V i)ᴴ = 1 := unitary_mul_conjTranspose _
  have e (i : ℕ) : u (φ i) = V i * diagonal (fun j => (regDiag (V i) (u (φ i)) j : ℂ)) * (V i)ᴴ :=
    reg_basis (pu _)
  obtain ⟨U,_,ψ,mon,a⟩ := (isCompact_closedBall (0 : Space d) (Real.sqrt d)).tendsto_subseq
    (x := V) (fun i => reg_basis_bound (pu (φ i)).isHermitian.eigenvectorUnitary)
  have v : Tendsto (fun i => u (φ (ψ i))) atTop (𝓝 X) := lu.comp (lm.comp mon.tendsto_atTop)
  have left : Uᴴ * U = 1 := by
    have c : Continuous (fun Z : Space d => Zᴴ * Z) := by fun_prop
    exact tendsto_nhds_unique ((c.tendsto U).comp a) (by simpa only [Function.comp_def,l]
      using (tendsto_const_nhds (x := (1 : Space d)) (f := atTop (α := ℕ))))
  have right : U * Uᴴ = 1 := mul_eq_one_comm.mp left
  have b : Tendsto (fun i => (V (ψ i), u (φ (ψ i)))) atTop (𝓝 (U,X)) :=
    a.prodMk_nhds v
  have eq : X = U * diagonal (fun j => (regDiag U X j : ℂ)) * Uᴴ := by
    have q := ((reg_power_cont (by norm_num : (0:ℝ)<1)).tendsto _).comp b
    change Tendsto (fun i => regPower 1 (V (ψ i)) (u (φ (ψ i)))) atTop
      (𝓝 (regPower 1 U X)) at q
    have k (i : ℕ) : regPower 1 (V i) (u (φ i)) = u (φ i) := by
      simpa only [regPower,Real.rpow_one] using (e i).symm
    simp only [k] at q
    simpa only [regPower,Real.rpow_one] using tendsto_nhds_unique v q
  rw [reg_power_basis px left right eq ph] at hs
  obtain ⟨i,k⟩ := (((reg_power_cont ph).tendsto _).comp b).eventually_mem hs |>.exists
  apply bad (ψ i)
  rw [reg_power_basis (pu _) (l _) (r _) (e _) ph]
  exact k

end QuantumSpectral

#print axioms QuantumSpectral.regDiag
#print axioms QuantumSpectral.regPower
#print axioms QuantumSpectral.reg_power_cont
#print axioms QuantumSpectral.reg_power_basis
#print axioms QuantumSpectral.reg_basis
#print axioms QuantumSpectral.reg_basis_bound
#print axioms QuantumSpectral.reg_power_lim
