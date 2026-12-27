import AcoCPair

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {p q : ℕ} {u v : ℝ}

scoped notation "catPhase" => (fun {k : ℕ} (u : ℝ) (i : Fin k) =>
  Real.exp (-(Real.log u) * ((Fin.val i:ℝ)/k)))

scoped notation "catValue" => (fun {k : ℕ} (u : ℝ) (r : Bool) (i : Fin k) =>
  ite (r = true) ((catPhase u i)^2) 1)

scoped notation "catNorm" => (fun (u : ℝ) (k : ℕ) (r : Bool) => ∑ i : Fin k, catValue u r i)

scoped notation "catAux" => (fun (u : ℝ) (k : ℕ) (r : Bool) =>
  Matrix.diagonal fun i : Fin k => ((catValue u r i / catNorm u k r : ℝ) : ℂ))

theorem cat_value_pos (u : ℝ) (r : Bool) (i : Fin q) : 0 < catValue u r i := by
  dsimp only
  split <;> positivity

theorem cat_aux_pd (u : ℝ) (hq : 0 < q) (r : Bool) : (catAux u q r).PosDef := by
  have h : 0 < catNorm u q r := sum_pos (fun i _ => cat_value_pos u r i)
    ⟨⟨0,hq⟩,mem_univ _⟩
  exact PosDef.diagonal (fun i => by exact_mod_cast div_pos (cat_value_pos u r i) h)

theorem cat_aux_state (u : ℝ) (hq : 0 < q) (r : Bool) : IsQuantumState (catAux u q r) := by
  have h : 0 < catNorm u q r := sum_pos (fun i _ => cat_value_pos u r i)
    ⟨⟨0,hq⟩,mem_univ _⟩
  refine ⟨(cat_aux_pd u hq r).posSemidef,?_⟩
  dsimp only
  rw [trace_diagonal,← Complex.ofReal_sum,← Finset.sum_div]
  exact (congrArg Complex.ofReal (div_self h.ne')).trans Complex.ofReal_one

theorem cat_aux_range (u : ℝ) (hq : 0 < q) (r : Bool) :
    LinearMap.range (catAux u q r).mulVecLin = ⊤ :=
  LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (cat_aux_pd u hq r).isUnit)

scoped notation "catLevel" => (fun {k : ℕ} (u v : ℝ) (x : Carrier k) (a : Bool) =>
  level u v (Prod.fst x,a) * catPhase u (Prod.snd x))

theorem cat_level_log (hu : 1 < u) (hv : 0 < v) (x : Carrier q) (a : Bool) :
    Real.log (catLevel u v x a) =
      Real.log (gain u v) - Real.log u * (catPlace (Real.log v/Real.log u) x +
        (if a then Real.log 5/Real.log u else 0)) := by
  have h := zero_lt_one.trans hu
  dsimp only
  rw [Real.log_mul (level_pos h hv _).ne' (Real.exp_pos _).ne',
    log_level h hv hu,Real.log_exp,catPlaceCore]
  ring

theorem cat_level_swap (hu : 1 < u) (hv : 0 < v) (hp : p < q)
    (he : (p:ℝ)/q = Real.log v/Real.log u) (x : Carrier q) (a : Bool) :
    catLevel u v (catSwap hp x) a = catLevel u v x a := by
  have hn (y : Carrier q) : 0 < catLevel u v y a :=
    mul_pos (level_pos (zero_lt_one.trans hu) hv _) (Real.exp_pos _)
  have h : Real.log (catLevel u v (catSwap hp x) a) = Real.log (catLevel u v x a) := by
    rw [cat_level_log hu hv,cat_level_log hu hv,← he,cat_place_swap]
  exact Real.log_injOn_pos (hn (catSwap hp x)) (hn x) h

end ArithmeticCriticalObstruction

