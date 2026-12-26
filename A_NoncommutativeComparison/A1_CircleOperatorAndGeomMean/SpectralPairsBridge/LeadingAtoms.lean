import CubicPath
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

variable {X : Mat 3} {b : Fin 3 → ℝ}

def leadAtom (Z : Mat 3) (t r : ℝ) :=
  upperCubic (firstSlope Z t r) (t * secondSlope Z r t) (t^2*r*Z.det.re)

def leadPair (Z : Mat 3) (t r : ℝ) :=
  upperCubic (secondSlope Z r t) (r * Z.det.re * firstSlope Z t r) (r^2*t*Z.det.re^2)

theorem lead_exact (p : Support A B X b) (ht : b midRank < b topRank)
    (hr : b endRank < b midRank) :
    ∀ᶠ j in atTop,
      let Z := normalized X b
      let t := (b midRank / b topRank)^j
      let r := (b endRank / b midRank)^j
      leadAtom Z t r = atoms p j topRank ∧
      leadPair Z t r = atoms p j topRank * atoms p j midRank := by
  let t := fun j : ℕ => (b midRank / b topRank)^j
  let r := fun j : ℕ => (b endRank / b midRank)^j
  let Z := normalized X b
  have f : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (p.positive _) (p.positive _)).le ((div_lt_one (p.positive _)).mpr ht)
  have g : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (p.positive _) (p.positive _)).le ((div_lt_one (p.positive _)).mpr hr)
  exact dual_upper (T := fun j => firstSlope Z (t j) (r j))
    (S := fun j => secondSlope Z (r j) (t j)) (g := Z.det.re)
    (x := fun j => atoms p j topRank) (y := fun j => atoms p j midRank)
    (z := fun j => atoms p j endRank)
    (normalized_pos p topRank) (ranked_corner_pos p) f g
    (triLine_tendsto _ (Z midRank midRank).re (Z endRank endRank).re f g)
    (triLine_tendsto _ (corner Z endRank topRank).re (corner Z midRank endRank).re g f)
    (fun j => pow_pos (div_pos (p.positive _) (p.positive _)) j)
    (fun j => pow_pos (div_pos (p.positive _) (p.positive _)) j)
    (fun j => atoms_pos p j _) (fun j => atoms_pos p j _) (fun j => atoms_pos p j _)
    (fun j => ranked_order p j (show (0 : Fin 3) ≤ 1 by decide))
    (fun j => ranked_order p j (show (1 : Fin 3) ≤ 2 by decide))
    (fun j => (ranked_forms p j).1) (fun j => (ranked_forms p j).2.1)
    (fun j => (ranked_forms p j).2.2)

theorem triLine_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : ℝ) {t r : E → ℝ} {z : E} (ht : AnalyticAt ℝ t z) (hr : AnalyticAt ℝ r z) :
    AnalyticAt ℝ (fun i => triLine a b c (t i) (r i)) z :=
  (analyticAt_const.add (ht.mul analyticAt_const)).add ((ht.mul hr).mul analyticAt_const)

theorem lead_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Support A B X b) {t r : E → ℝ} {z : E} (ht : AnalyticAt ℝ t z)
    (hr : AnalyticAt ℝ r z) (tz : t z = 0) (rz : r z = 0) :
    let Z := normalized X b
    AnalyticAt ℝ (fun i => leadAtom Z (t i) (r i)) z ∧
    AnalyticAt ℝ (fun i => leadPair Z (t i) (r i)) z ∧
    0 < leadAtom Z (t z) (r z) ∧ 0 < leadPair Z (t z) (r z) ∧ 0 < Z.det.re := by
  let Z := normalized X b
  have a : 0 < firstSlope Z (t z) (r z) := by
    simpa [firstSlope,triLine,tz,Z] using normalized_pos p topRank
  have d : 0 < secondSlope Z (r z) (t z) := by
    simpa [secondSlope,triLine,rz,Z] using ranked_corner_pos p
  have T : AnalyticAt ℝ (fun i => firstSlope Z (t i) (r i)) z :=
    triLine_analytic _ _ _ ht hr
  have S : AnalyticAt ℝ (fun i => secondSlope Z (r i) (t i)) z :=
    triLine_analytic _ _ _ hr ht
  have g : 0 < Z.det.re := by
    unfold Z
    rw [normalized_det p 0]
    exact Finset.prod_pos fun i _ => atoms_pos p 0 _
  dsimp only
  refine ⟨?_,?_,?_,?_,g⟩
  · exact upperCubic_analytic (s := fun i => t i * secondSlope Z (r i) (t i))
      (d := fun i => t i^2*r i*Z.det.re)
      T (ht.mul S) (((ht.pow 2).mul hr).mul analyticAt_const) a
      (by simp [tz]) (by simp [tz])
  · exact upperCubic_analytic (s := fun i => r i*Z.det.re*firstSlope Z (t i) (r i))
      (d := fun i => r i^2*t i*Z.det.re^2)
      S ((hr.mul analyticAt_const).mul T) (((hr.pow 2).mul ht).mul analyticAt_const) d
      (by simp [rz]) (by simp [rz])
  · rw [leadAtom,show t z * _ = 0 by rw [tz,zero_mul],
      show t z ^ 2 * _ * _ = 0 by simp [tz], upperCubic_zero a]
    exact a
  · rw [leadPair,show r z * _ * _ = 0 by simp [rz],
      show r z ^ 2 * _ * _ = 0 by simp [rz], upperCubic_zero d]
    exact d

end SpectralPairs
