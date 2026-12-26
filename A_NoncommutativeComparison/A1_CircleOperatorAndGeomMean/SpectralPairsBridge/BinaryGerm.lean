import BinaryRoots
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

theorem analytic_sqrt_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have a : AnalyticAt ℝ (fun t => Real.exp (Real.log t * (1 / 2))) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  apply a.congr
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

theorem largeRoot_zero {a : ℝ} (ha : 0 < a) (c d : ℝ) : largeRoot a c d 0 = a := by
  simp only [largeRoot, zero_mul, add_zero, mul_zero, sub_zero, Real.sqrt_sq ha.le]
  ring

theorem largeRoot_analytic {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    AnalyticAt ℝ (largeRoot a c d) 0 := by
  have e : AnalyticAt ℝ (fun z : ℝ => a + z*c) 0 :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have f : AnalyticAt ℝ (fun z : ℝ => (a + z*c)^2 - 4*z*d) 0 :=
    (e.pow 2).sub ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  have pos : 0 < (a + (0:ℝ)*c)^2 - 4*0*d := by simpa using pow_pos ha 2
  have g := (analytic_sqrt_pos pos).comp (f := fun z : ℝ => (a + z*c)^2 - 4*z*d) f
  exact (e.add g).div (show AnalyticAt ℝ (fun _ : ℝ => (2:ℝ)) 0 from analyticAt_const)
    (by norm_num)

variable {X : Mat 2} {b : Fin 2 → ℝ}

def binaryMoment (X : Mat 2) (b : Fin 2 → ℝ) (t : Option Unit → ℝ) :=
  let Z := normalized X b
  let g := largeRoot (Z hi hi).re (Z lo lo).re Z.det.re (t (some ()))
  b hi * Real.exp (t none * Real.log g) +
    b lo * Real.exp (t none * Real.log (Z.det.re / g))

theorem binary_analytic (p : Support A B X b) :
    AnalyticAt ℝ (binaryMoment X b) 0 := by
  let Z := normalized X b
  let G := largeRoot (Z hi hi).re (Z lo lo).re Z.det.re
  have a : 0 < (Z hi hi).re := normalized_pos p hi
  have d : 0 < Z.det.re := by
    unfold Z
    rw [normalized_det p 0]
    exact Finset.prod_pos fun i _ => atoms_pos p 0 i
  have e : 0 < G 0 := by unfold G; rw [largeRoot_zero a]; exact a
  have f : AnalyticAt ℝ G 0 := largeRoot_analytic a _ _
  have g : AnalyticAt ℝ (fun z => Z.det.re / G z) 0 := analyticAt_const.div f e.ne'
  have t (i : Option Unit) : AnalyticAt ℝ (fun z : Option Unit → ℝ => z i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit => ℝ) i).analyticAt 0
  have l := ((analyticAt_log e).comp f).comp
    (f := fun z : Option Unit → ℝ => z (some ())) (t (some ()))
  have r := ((analyticAt_log (div_pos d e)).comp
    (f := fun z => Z.det.re / G z) g).comp
    (f := fun z : Option Unit → ℝ => z (some ())) (t (some ()))
  exact (analyticAt_const.mul ((t none).mul l).rexp).add
    (analyticAt_const.mul ((t none).mul r).rexp)

theorem binary_value (p : Support A B X b) (j : ℕ) (u : ℝ) :
    binaryMoment X b (fun a => Option.elim a u (fun _ => (b lo / b hi)^j)) =
      moment b (atoms p j) u := by
  rw [moment, sum_rank_two, (binary_atoms p j).1, (binary_atoms p j).2]
  rfl

theorem binary_germ (p : Support A B X b) (hb : b lo < b hi) :
    0 < b lo / b hi ∧ b lo / b hi < 1 ∧
    ∃ F : (Option Unit → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ j : ℕ, ∀ u : ℝ, F (fun a => Option.elim a u (fun _ => (b lo / b hi)^j)) =
        moment b (atoms p j) u :=
  ⟨div_pos (p.positive lo) (p.positive hi), (div_lt_one (p.positive hi)).mpr hb,
   binaryMoment X b, binary_analytic p, binary_value p⟩

end SpectralPairs
