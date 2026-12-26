import DoubleSpace

noncomputable section
namespace SpectralPairs
open Matrix
variable {X Y : Mat 3}

theorem link_trace (X : Mat 3) :
    (linkBlock X).trace = X 0 2 * X 2 0 + X 1 2 * X 2 1 := by
  rw [trace_fin_two]
  rfl

theorem link_entries (h : X.IsHermitian) :
    (linkBlock X) 0 0 = sq (X 2 0) ∧ (linkBlock X) 1 1 = sq (X 1 2) := by
  change X 0 2 * X 2 0 = _ ∧ X 1 2 * X 2 1 = _
  simp only [sq, h.apply, mul_comm, and_self]

theorem matched_link (h : X.IsHermitian) (k : Y.IsHermitian)
    {w : Fin 2 → ℂ} (f : pairBlock X = diagonal w) (g : pairBlock Y = diagonal w)
    (l : X 2 2 = Y 2 2) (t : X.det = Y.det)
    (r : (linkBlock X) 0 0 = (linkBlock Y) 0 0)
    (s : (linkBlock X) 1 1 = (linkBlock Y) 1 1) (a b : ℂ) :
    Both X (diagonal ![a,a,b]) Y (diagonal ![a,a,b]) := by
  have e (i j : Fin 2) : X i.castSucc j.castSucc = Y i.castSucc j.castSucc :=
    congrArg (fun Z => Z i j) (f.trans g.symm)
  refine of_edges h k ?_ (congrArg sq (e 0 1)) ?_ ?_ t _
  · intro i
    fin_cases i
    · exact e 0 0
    · exact e 1 1
    · exact l
  · exact (link_entries h).2.symm.trans (s.trans (link_entries k).2)
  · exact (link_entries h).1.symm.trans (r.trans (link_entries k).1)

theorem arrow_det {w : Fin 2 → ℂ} (f : pairBlock X = diagonal w) :
    X.det = w 0 * w 1 * X 2 2 - w 0 * (linkBlock X) 1 1 - w 1 * (linkBlock X) 0 0 := by
  have e (i j : Fin 2) : X i.castSucc j.castSucc = diagonal w i j :=
    congrArg (fun Z => Z i j) f
  have p : X 0 0 = w 0 := e 0 0
  have q : X 1 1 = w 1 := e 1 1
  have r : X 0 1 = 0 := e 0 1
  have s : X 1 0 = 0 := e 1 0
  rw [det_fin_three, p, q, r, s]
  change _ = _ - w 0 * (X 1 2 * X 2 1) - w 1 * (X 0 2 * X 2 0)
  ring

theorem two_roots (h : X.IsHermitian) (k : Y.IsHermitian)
    {w : Fin 2 → ℂ} (f : pairBlock X = diagonal w) (g : pairBlock Y = diagonal w)
    (l : X 2 2 = Y 2 2) (t : X.det = Y.det)
    (z : (linkBlock X).trace = (linkBlock Y).trace) (a b : ℂ) :
    Both X (diagonal ![a,a,b]) Y (diagonal ![a,a,b]) := by
  by_cases hw : w 0 = w 1
  · have eq : diagonal w = w 0 • (1 : Mat 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hw]
    obtain ⟨U,V,d,u,v,r,s⟩ := diagonalize (link_herm h) (link_herm k)
      (by rw [charpoly_fin_two, charpoly_fin_two, link_det, link_det, z])
    have ex := extend_unitary u
    have ey := extend_unitary v
    apply (both_unitary _ ex (A := X) (G := turn (extend U) X) rfl (extend_anchor u a b)).trans
    refine Both.trans ?_ (both_unitary _ ey (A := Y) (G := turn (extend V) Y)
      rfl (extend_anchor v a b)).symm
    have el : linkBlock (turn (extend U) X) = linkBlock (turn (extend V) Y) := by
      rw [turn_link, turn_link, r, s]
    exact matched_link (turn_herm h _) (turn_herm k _) (w := w)
      (by rw [turn_pair, f, eq, turn_scalar u]) (by rw [turn_pair, g, eq, turn_scalar v])
      (by rw [turn_last, turn_last, l]) (by rw [turn_det ex, turn_det ey, t])
      (congrArg (fun Z => Z 0 0) el) (congrArg (fun Z => Z 1 1) el) a b
  · rw [arrow_det f, arrow_det g, l] at t
    rw [trace_fin_two, trace_fin_two] at z
    have r : (linkBlock X) 0 0 = (linkBlock Y) 0 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
      linear_combination t + w 0 * z
    rw [r] at z
    exact matched_link h k f g l (by rw [arrow_det f, arrow_det g, l]; exact t)
      r (add_left_cancel z) a b

theorem repeated_anchor (h : X.IsHermitian) (k : Y.IsHermitian)
    (p : (pairBlock X).trace = (pairBlock Y).trace)
    (q : (pairBlock X).det = (pairBlock Y).det)
    (l : X 2 2 = Y 2 2) (t : X.det = Y.det)
    (z : (linkBlock X).trace = (linkBlock Y).trace) (a b : ℂ) :
    Both X (diagonal ![a,a,b]) Y (diagonal ![a,a,b]) := by
  have hx : (pairBlock X).IsHermitian := h.submatrix _
  have hy : (pairBlock Y).IsHermitian := k.submatrix _
  obtain ⟨U,V,w,u,v,r,s⟩ := diagonalize hx hy (by rw [charpoly_fin_two, charpoly_fin_two, p, q])
  have ex := extend_unitary u
  have ey := extend_unitary v
  apply (both_unitary _ ex (A := X) (G := turn (extend U) X) rfl (extend_anchor u a b)).trans
  refine Both.trans ?_ (both_unitary _ ey (A := Y) (G := turn (extend V) Y)
    rfl (extend_anchor v a b)).symm
  exact two_roots (turn_herm h _) (turn_herm k _) (w := w)
    (by rw [turn_pair, r]) (by rw [turn_pair, s])
    (by rw [turn_last, turn_last, l]) (by rw [turn_det ex, turn_det ey, t])
    (by rw [turn_link, turn_link, turn_trace u, turn_trace v, z]) a b

end SpectralPairs
