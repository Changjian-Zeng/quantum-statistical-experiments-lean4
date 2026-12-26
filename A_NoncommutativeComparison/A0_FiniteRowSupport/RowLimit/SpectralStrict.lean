import SpectralOverlap

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
open scoped ENNReal Classical
set_option maxHeartbeats 1500000
variable {T : Type}

theorem height_strict {X Y : Table T} (hx : shared X) (hy : shared Y)
    (hn : ¬ constant Y) (h : point Y ∈ cone (point X)) :
    0 < height (origin (point X)) ⟨point Y,h⟩ := by
  unfold constant at hn
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  obtain ⟨k,hk⟩ := hx
  let a : ℝ := min (1/2) (min (X.row i k) (X.row j k))
  have ha : 0 < a := lt_min (by norm_num)
    (lt_min (lt_of_le_of_ne (X.nonneg _ _) (hk _).symm)
      (lt_of_le_of_ne (X.nonneg _ _) (hk _).symm))
  have h1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hi : a ≤ X.row i k := (min_le_right _ _).trans (min_le_left _ _)
  have hj : a ≤ X.row j k := (min_le_right _ _).trans (min_le_right _ _)
  have hA : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha h1)
  have hB : 0 < -Real.log (overlap Y i j) :=
    neg_pos.mpr (Real.log_neg (overlap_pos hy i j) (overlap_lt hij))
  refine lt_of_lt_of_le (div_pos hB hA) (le_csInf (scale_nonempty (dominates _) _) ?_)
  rintro _ ⟨n,m,hp,e,rfl⟩
  change n • point Y ≤ m • point X at e
  rw [← point_word,← point_word] at e
  have bound (s : T) (hs : a ≤ X.row s k) :
      a^m ≤ (word X m).row s (fun _ => k) := by
    simpa [word,law] using pow_le_pow_left₀ ha.le hs m
  have u := atom_bound (X := word X m) (Y := word Y n) e (fun _ => k) i j
    (pow_nonneg ha.le m) (bound i hi) (bound j hj)
  rw [overlap_word] at u
  have v := Real.log_le_log (pow_pos ha m) u
  rw [Real.log_pow,Real.log_pow] at v
  rw [div_le_div_iff₀ hA (by positivity)]
  linarith

theorem list_maximum [Fintype T] {X Y : Table T} (hx : shared X)
    (h : ordered X Y ∧ shared Y) (hn : ¬ constant Y) :
    ∃ f : Tests (origin (point X)),
      0 < f.val ⟨point Y,(shared_iff hx).mpr h⟩ ∧
      IsGreatest (Set.range (fun g : Tests (origin (point X)) =>
        g.val ⟨point Y,(shared_iff hx).mpr h⟩)) (f.val ⟨point Y,(shared_iff hx).mpr h⟩) ∧
      listValue X Y hx = (ENNReal.ofReal (f.val ⟨point Y,(shared_iff hx).mpr h⟩))⁻¹ := by
  have pos := height_strict hx h.2 hn ((shared_iff hx).mpr h)
  obtain ⟨f,hf⟩ := attain (cone_base _) (dominates _) pos
  refine ⟨f,by rw [hf]; exact pos,⟨⟨f,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨g,rfl⟩
    exact (test_le (dominates _) g.property.1 g.property.2.1 _).trans_eq hf.symm
  rw [listValue,dite_eq_left h,ite_eq_right hn,maximum (cone_base _) (dominates _),hf]

end ListSpectrum

#print axioms ListSpectrum.height_strict
#print axioms ListSpectrum.list_maximum
