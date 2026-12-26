import Reconstruction
import Stochastic
noncomputable section
namespace SpectralPairs
open Matrix
variable {n m N : ℕ} {b x : Fin n → ℝ} {c y : Fin m → ℝ}

theorem single_mass (h : Function.Injective x) (b : Fin n → ℝ) (i : Fin n) :
    mass b x (x i) = b i := by simp [mass, h.eq_iff]

theorem atomic_matching (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j)
    (hx : Function.Injective x) (hy : Function.Injective y) (e : mass b x = mass c y) :
    ∃ σ : Fin n ≃ Fin m, (∀ i, x i = y (σ i)) ∧ (∀ i, b i = c (σ i)) := by
  have h (i) : ∃ j, y j = x i := mass_hit (by rw [← e]; exact mass_pos hb x i)
  choose f hf using h
  have bij : Function.Bijective f := by
    constructor
    · intro i j t
      exact hx ((hf i).symm.trans ((congrArg y t).trans (hf j)))
    · intro j
      obtain ⟨i,hi⟩ := mass_hit (b := b) (x := x) (r := y j)
        (by rw [e]; exact mass_pos hc y j)
      exact ⟨i, hy ((hf i).trans hi)⟩
  refine ⟨Equiv.ofBijective f bij, fun i => (hf i).symm, fun i => ?_⟩
  change b i = c (f i)
  rw [← single_mass hx b i, e, ← hf i, single_mass hy]

def rootPoly (b x : Fin n → ℝ) (j : ℕ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (((b i ^ (j+1) * x i : ℝ) : ℂ)))

def atomData (X : Mat n) (b : Fin n → ℝ) (j : ℕ) (x : Fin n → ℝ) : Prop :=
  (twist X (fun i => (b i : ℂ)) j).charpoly = rootPoly b x j

theorem match_poly (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j)
    (hx : Function.Injective x) (hy : Function.Injective y) (e : mass b x = mass c y) (j : ℕ) :
    rootPoly b x j = rootPoly c y j := by
  obtain ⟨σ,f,g⟩ := atomic_matching hb hc hx hy e
  exact Fintype.prod_equiv σ _ _ (fun i => by rw [f i, g i])

def Matched (X : Mat n) (b : Fin n → ℝ) (Y : Mat m) (c : Fin m → ℝ) (j : ℕ) : Prop :=
  ∃ x y, atomData X b j x ∧ atomData Y c j y ∧
    Function.Injective x ∧ Function.Injective y ∧ mass b x = mass c y

theorem three_samples {X : Mat n} {Y : Mat m} (hn : n ≤ 3)
    (h : X.IsHermitian) (k : Y.IsHermitian)
    (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j)
    (e : ∀ j, N ≤ j → j ≤ N + 2 → Matched X b Y c j) :
    n = m ∧ Both X (diagReal b) Y (diagReal c) := by
  obtain ⟨x,y,_,_,hx,hy,t⟩ := e N le_rfl (by omega)
  obtain ⟨σ,_,g⟩ := atomic_matching hb hc hx hy t
  have nm : n = m := by simpa using Fintype.card_congr σ
  subst m
  refine ⟨rfl, Both.trans ?_ (both_permute σ.symm Y (fun i => (c i : ℂ))).symm⟩
  have ec : (fun i => (c i : ℂ)) ∘ σ.symm.symm = fun i => (b i : ℂ) := by
    funext i
    exact congrArg Complex.ofReal (g i).symm
  rw [ec]
  apply small_pencil (N := N) hn h (k.submatrix σ) (fun i => Complex.ofReal_ne_zero.mpr (hb i).ne')
  intro j l r
  obtain ⟨u,v,du,dv,hu,hv,s⟩ := e j l r
  have p : twist (Y.submatrix σ σ) (fun i => (b i : ℂ)) j =
      reindex σ.symm σ.symm (twist Y (fun i => (c i : ℂ)) j) := by
    ext i a
    simp only [twist, diagonal_mul, reindex_apply, submatrix_apply, Equiv.symm_symm, g]
  rw [p, charpoly_reindex]
  exact du.trans ((match_poly hb hc hu hv s j).trans dv.symm)

end SpectralPairs
