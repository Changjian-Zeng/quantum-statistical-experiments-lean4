import StaticAtoms
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {m d n k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
  {b x : Fin n → ℝ} {c y : Fin k → ℝ}

theorem full_atoms (hb : ∀ i, 0 < b i) (hk : k ≤ n)
    (h : mass b x = mass c y) (ix : Function.Injective x) : Function.Injective y := by
  have r (i : Fin n) : ∃ a, y a = x i := by
    apply mass_hit (b := c)
    rw [← h]
    exact mass_pos hb _ _
  choose f hf using r
  have inj : Function.Injective f := fun i j e =>
    ix ((hf i).symm.trans ((congrArg y e).trans (hf j)))
  have card := Fintype.card_le_of_injective f inj
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, le_antisymm card (by simpa using hk)⟩).2
  intro i j e
  obtain ⟨a,rfl⟩ := surj i
  obtain ⟨l,rfl⟩ := surj j
  rw [hf,hf] at e
  exact congrArg f (ix e)

theorem recurrent_matches (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3)
    (e : ∃ᶠ j in atTop, Matched X b Y c j) : n = k ∧ Both A B C D := by
  obtain ⟨_,x,y,_,_,hx,hy,t⟩ := e.exists
  obtain ⟨σ,_,g⟩ := atomic_matching p.positive q.positive hx hy t
  have nm : n = k := by simpa using Fintype.card_congr σ
  subst k
  refine ⟨rfl,p.both.symm.trans (Both.trans ?_ q.both)⟩
  refine Both.trans ?_ (both_permute σ.symm Y (fun i => (c i : ℂ))).symm
  have ec : (fun i => (c i : ℂ)) ∘ σ.symm.symm = fun i => (b i : ℂ) := by
    funext i
    exact congrArg Complex.ofReal (g i).symm
  rw [ec]
  apply small_pencil (N := 0) hn p.faithful.isHermitian (q.faithful.isHermitian.submatrix σ)
    (fun i => Complex.ofReal_ne_zero.mpr (p.positive i).ne')
  intro j _ _
  apply recurrent_pencil p.positive _ j
  refine e.mono ?_
  rintro i ⟨u,v,du,dv,hu,hv,s⟩
  have eq : twist (Y.submatrix σ σ) (fun l => (b l : ℂ)) i =
      reindex σ.symm σ.symm (twist Y (fun l => (c l : ℂ)) i) := by
    ext a l
    simp only [twist, diagonal_mul, reindex_apply, submatrix_apply, Equiv.symm_symm, g]
  rw [eq, charpoly_reindex]
  exact du.trans ((match_poly p.positive q.positive hu hv s i).trans dv.symm)

theorem larger_atoms (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3) (hk : k ≤ n)
    (hm : ∀ᶠ j in atTop, mass b (atoms p j) = mass c (atoms q j))
    (ix : ∃ᶠ j in atTop, Function.Injective (atoms p j)) : n = k ∧ Both A B C D := by
  apply recurrent_matches p q hn
  apply frequently_atTop.mpr
  intro a
  obtain ⟨j,hj,f,g⟩ := frequently_atTop.mp (ix.and_eventually hm) (a+1)
  refine ⟨j-1,by omega,_,_,atoms_factor p _,atoms_factor q _,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)]
  exact ⟨f,full_atoms p.positive hk g f,g⟩

theorem larger_interval (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3) (hk : k ≤ n)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (ix : ∃ᶠ j in atTop, Function.Injective (atoms p j))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    n = k ∧ Both A B C D := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  exact larger_atoms p q hn hk (recover_atoms p q hp hq E ha hz e) ix

theorem larger_simple (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3) (hk : k ≤ n)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (ix : Function.Injective (rootsAt p 0))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    n = k ∧ Both A B C D :=
  larger_interval p q hn hk hp hq E (simple_separation p hn ix).frequently hl hr h

theorem larger_three {X : Mat 3} {b : Fin 3 → ℝ}
    (p : Support A B X b) (q : Support C D Y c) (hk : k ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (ix : SeparateThree X b)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    3 = k ∧ Both A B C D :=
  larger_interval p q le_rfl hk hp hq E (injective_three p ix).frequently hl hr h

theorem larger_two {X : Mat 2} {b : Fin 2 → ℝ}
    (p : Support A B X b) (q : Support C D Y c) (hk : k ≤ 2)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (hne : ¬ Commute X (diagReal b))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    2 = k ∧ Both A B C D :=
  larger_simple p q (by decide) hk hp hq E (binary_nondiagonal p hne) hl hr h

end SpectralPairs
