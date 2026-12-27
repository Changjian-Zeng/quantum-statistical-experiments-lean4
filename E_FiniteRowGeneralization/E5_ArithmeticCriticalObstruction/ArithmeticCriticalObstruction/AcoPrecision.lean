import AcoCertificates

namespace ArithmeticCriticalObstruction
open Filter Topology

def MatrixName (z : ℝ) (f : ℕ → Coord → ℚ) : Prop :=
  ∀ m c, |entryAt z c - (f m c : ℝ)| ≤ (1/2:ℝ)^m

theorem strict_name (z : ℝ) :
    ∃ f : ℕ → Coord → ℚ, ∀ m c, |entryAt z c - (f m c : ℝ)| < (1/2:ℝ)^m := by
  have h (m : ℕ) (c : Coord) : ∃ a : ℚ,
      |entryAt z c - (a:ℝ)| < (1/2:ℝ)^m := by
    obtain ⟨a,l,u⟩ := exists_rat_btwn
      (show entryAt z c - (1/2:ℝ)^m < entryAt z c from sub_lt_self _ (by positivity))
    exact ⟨a,by rw [abs_of_pos (sub_pos.mpr u)]; linarith⟩
  exact Classical.skolem.mp (fun m => Classical.skolem.mp (h m))

theorem matrix_finite_precision {P : ℝ → ℝ → Prop} (hP : CriticalQuestion P)
    (dec : (ℕ → Coord → ℚ) → Prop)
    (hoc : ∀ t ∈ Set.Icc (1/3:ℝ) (2/3), ∀ f, MatrixName (curveZ t) f →
      (dec f ↔ P 2 (curveZ t)⁻¹))
    (hf : ∀ x ∈ CurveNo, ∀ f, MatrixName x f → ∃ m : ℕ,
      ∀ y ∈ CurveYes, ∀ g, MatrixName y g → (∀ k ≤ m, f k = g k) → (dec f ↔ dec g)) :
    False := by
  obtain ⟨x,xs,hx,hxs,hl,_⟩ := curve_generic ∅ Set.countable_empty
  obtain ⟨f,hs⟩ := strict_name x
  obtain ⟨m,hm⟩ := hf x hx f (fun n c => (hs n c).le)
  have memx : x ∈ CurveBand := by
    obtain ⟨t,ht,_,rfl⟩ := hx
    rw [← curve_interval]
    exact ⟨_,ht,rfl⟩
  have mems (n) : xs n ∈ CurveBand := by
    obtain ⟨q,hq,h⟩ := hxs n
    rw [← curve_interval]
    exact ⟨_,hq,h⟩
  have he (c : Coord) : Tendsto (fun n => entryAt (xs n) c) atTop (𝓝 (entryAt x c)) := by
    obtain ⟨Q,L,h⟩ := entry_axis
    rw [(h x memx).2]
    exact (((L c).continuous.continuousAt.tendsto.comp hl).div
      (Q.continuous.continuousAt.tendsto.comp hl) (h x memx).1).congr'
      (Eventually.of_forall fun n => ((h _ (mems n)).2 c).symm)
  have ev (k : Fin (m+1)) (c : Coord) : ∀ᶠ n in atTop,
      |entryAt (xs n) c - (f k c : ℝ)| < (1/2:ℝ)^k.val :=
    ((he c).sub_const _).abs.eventually (gt_mem_nhds (hs _ _))
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun k => eventually_all.mpr (ev k)).exists
  obtain ⟨g,hg⟩ := strict_name (xs n)
  let v (k : ℕ) := if k ≤ m then f k else g k
  have hv : MatrixName (xs n) v := by
    intro k c
    dsimp only [v]
    split
    next e => exact (hn ⟨k,by omega⟩ c).le
    next => exact (hg k c).le
  have eq := hm (xs n) (hxs n) v hv (by intro k hk; simp [v,hk])
  obtain ⟨q,hq,h⟩ := hxs n
  rw [← h] at hv
  have hd := eq.mpr ((hoc q hq v hv).mpr ((question_curve hP hq).mpr (fun e => e ⟨q,rfl⟩)))
  obtain ⟨t,ht,hi,rfl⟩ := hx
  exact (question_curve hP ht).mp ((hoc t ht f (fun k c => (hs k c).le)).mp hd) hi

end ArithmeticCriticalObstruction

