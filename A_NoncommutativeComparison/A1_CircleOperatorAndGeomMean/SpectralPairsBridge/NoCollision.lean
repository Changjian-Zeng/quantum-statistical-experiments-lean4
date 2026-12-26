import ExpSequence
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

def discr (x y t s d : ℂ) :=
  y^3 * (t*s - d)^2 + x*y^2 * (t*s*d - t^3*d - s^3 - 3*d^2) +
    x^2*y * (t*s*d + 3*d^2) - x^3*d^2

def edge (x y a b : ℂ) := y * (a+b)^2 - x*a*b

set_option maxHeartbeats 1200000 in
theorem discr_edges (x y a b c : ℂ) :
    discr x y (a+b+c) (a*b+b*c+c*a) (a*b*c) =
      edge x y a b * edge x y b c * edge x y c a := by
  unfold discr edge
  ring

theorem edge_zero (a b t : ℂ) : edge ((a+b)^2) (a*b) (a*t) (b*t) = 0 := by
  unfold edge
  ring

def gap (X : Mat 3) (b : Fin 3 → ℝ) (i k : Fin 3) (j : ℕ) :=
  let Z := twist X (fun l => (b l : ℂ)) j
  let a := (b i : ℂ)^j
  let c := (b k : ℂ)^j
  discr ((a+c)^2) (a*c) Z.trace (second Z) Z.det

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

def normalized (X : Mat n) (b : Fin n → ℝ) : Mat n :=
  diagonal (fun i => (b i : ℂ)⁻¹) * X

theorem at_power (p : Support A B X b) (j : ℕ) :
    (twist (normalized X b) (fun i => (b i : ℂ)) j).charpoly =
      (turn (halfPower b (j : ℝ)) X).charpoly := by
  have e : (halfPower b (j : ℝ))ᴴ * halfPower b (j : ℝ) =
      diagonal (fun i => (b i : ℂ)^j * (b i : ℂ)⁻¹) := by
    rw [halfPower, diagReal, diagonal_conjTranspose, diagonal_mul_diagonal]
    apply diagonal_eq_diagonal_iff.mpr
    intro i
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.rpow_add (p.positive i)]
    rw [show ((j : ℝ)-1) / 2 + (↑j-1) / 2 = j-1 by ring,
      Real.rpow_sub (p.positive i), Real.rpow_natCast, Real.rpow_one,
      Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv]
  rw [twist, normalized, ← Matrix.mul_assoc, diagonal_mul_diagonal, ← e, Matrix.mul_assoc,
    charpoly_mul_comm, turn]

theorem spectral_diagonal (p : Support A B X b) (j : ℕ) :
    (twist (normalized X b) (fun i => (b i : ℂ)) j).charpoly =
      (diagonal (fun i => (b i : ℂ)^j * (atoms p j i : ℂ))).charpoly := by
  rw [at_power p, (scaled_pos p _).isHermitian.charpoly_eq, charpoly_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  rw [atoms, Complex.ofReal_div, Complex.ofReal_pow,
    mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (p.positive i).ne'))]
  rfl

section Three
variable {X : Mat 3} {b : Fin 3 → ℝ}

theorem gap_geometric (hb : ∀ i, 0 < b i) (X : Mat 3) (i k : Fin 3) :
    GeometricSum (gap X b i k) := by
  let v (l) := (b l : ℂ)
  have w (l) : GeometricSum (fun j => v l ^ j) := GeometricSum.power (hb l)
  have t : GeometricSum (fun j => (twist X v j).trace) := by
    simp only [trace_fin_three, twist, diagonal_mul]
    exact (((w 0).mul (.const _)).add ((w 1).mul (.const _))).add ((w 2).mul (.const _))
  have s : GeometricSum (fun j => second (twist X v j)) := by
    simp only [twist_second, mul_pow]
    exact ((((w 0).mul (w 1)).mul (.const _)).add (((w 1).mul (w 2)).mul (.const _))).add
      (((w 2).mul (w 0)).mul (.const _))
  have d : GeometricSum (fun j => (twist X v j).det) := by
    simp only [twist, det_mul, det_diagonal, Fin.prod_univ_three]
    exact (((w 0).mul (w 1)).mul (w 2)).mul (.const _)
  have x := ((GeometricSum.power (hb i)).add (GeometricSum.power (hb k))).pow 2
  have y := (GeometricSum.power (hb i)).mul (GeometricSum.power (hb k))
  have sd := (t.mul s).mul d
  have q := (GeometricSum.const 3).mul (d.pow 2)
  exact ((((y.pow 3).mul (((t.mul s).sub d).pow 2)).add
    ((x.mul (y.pow 2)).mul (((sd.sub ((t.pow 3).mul d)).sub (s.pow 3)).sub q))).add
    (((x.pow 2).mul y).mul (sd.add q))).sub ((x.pow 3).mul (d.pow 2))

def scaled (p : Support A B X b) (j : ℕ) (i : Fin 3) :=
  (b i : ℂ)^j * (atoms p j i : ℂ)

theorem gap_eval (p : Support A B X b) (i k : Fin 3) (j : ℕ) :
    gap (normalized X b) b i k j =
      let x := ((b i : ℂ)^j + (b k : ℂ)^j)^2
      let y := (b i : ℂ)^j * (b k : ℂ)^j
      let z := scaled p j
      edge x y (z 0) (z 1) * edge x y (z 1) (z 2) * edge x y (z 2) (z 0) := by
  have h : (twist (normalized X b) (fun i => (b i : ℂ)) j).charpoly =
      (diagonal (scaled p j)).charpoly := spectral_diagonal p j
  unfold gap
  simp only [trace_match h, second_match h, det_match h]
  simp only [trace_fin_three, det_diagonal,
    Fin.prod_univ_three, second, corner, diagonal_apply_eq]
  simp [discr_edges]

theorem gap_cycle (p : Support A B X b) (j : ℕ) :
    (atoms p j 0 = atoms p j 1 → gap (normalized X b) b 0 1 j = 0) ∧
    (atoms p j 1 = atoms p j 2 → gap (normalized X b) b 1 2 j = 0) ∧
    (atoms p j 2 = atoms p j 0 → gap (normalized X b) b 2 0 j = 0) := by
  refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [gap_eval p] <;>
    simp only [scaled, e, edge_zero, zero_mul, mul_zero]

def SeparateThree (X : Mat 3) (b : Fin 3 → ℝ) : Prop :=
  (∃ j, gap (normalized X b) b 0 1 j ≠ 0) ∧ (∃ j, gap (normalized X b) b 1 2 j ≠ 0) ∧ (∃ j, gap (normalized X b) b 2 0 j ≠ 0)

theorem injective_three (p : Support A B X b) (e : SeparateThree X b) :
    ∀ᶠ j in atTop, Function.Injective (atoms p j) := by
  obtain ⟨⟨_,a⟩,⟨_,c⟩,⟨_,d⟩⟩ := e
  have t := gap_geometric p.positive (normalized X b)
  have l : ∀ᶠ j in atTop, Function.Injective (atoms p j) := by
    filter_upwards [(t 0 1).eventual a, (t 1 2).eventual c, (t 2 0).eventual d] with j r s u
    obtain ⟨f,g,h⟩ := gap_cycle p j
    intro i k eq
    fin_cases i <;> fin_cases k <;> try rfl
    · exact (r (f eq)).elim
    · exact (u (h eq.symm)).elim
    · exact (r (f eq.symm)).elim
    · exact (s (g eq)).elim
    · exact (u (h eq)).elim
    · exact (s (g eq.symm)).elim
  exact l

end Three
end SpectralPairs
