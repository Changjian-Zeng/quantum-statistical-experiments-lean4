import Concentration
noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {h d f n m k p q D : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {aux : Bool}

theorem repeat_exact (hx : ∀ i, IsFaithfulState (X i))
    (F : Exact (copies X p) (copies Y q)) (L : ℕ) :
    Exact (copies X (p*L)) (copies Y (q*L)) := by
  induction L with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact exact_empty X Y (fun i => (hx i).2) 0
  | succ L ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact exact_add (X := X) (Y := Y) ih F

theorem chain {ι ο γ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype γ] [DecidableEq γ] {A : Fin h → Matrix ι ι ℂ} {B : Fin h → Matrix ο ο ℂ}
    {C : Fin h → Matrix γ γ ℂ} (F : RankExact k A B) (G : Exact B C) :
    RankExact k A C := by
  obtain ⟨Φ,hr,hΦ⟩ := F
  obtain ⟨Ψ,hΨ⟩ := G
  refine ⟨Ψ.comp Φ, fun j => ?_, fun i => ?_⟩
  · exact (rank_mul_le_right _ _).trans (hr (finProdFinEquiv.symm j).2)
  · rw [CPTPMap.comp_apply,hΦ,hΨ]

def Cross (aux : Bool) (X : Fin h → Space d) (Y : Fin h → Space f) (n m k : ℕ) :=
  0 < k ∧ (RankExact k (copies X n) (copies Y m) ∨
    (aux = true ∧ ∃ a, ∃ A : Fin h → Space a, Admissible A ∧
      RankExact k (fun i => copies X n i ⊗ₖ A i) (fun i => copies Y m i ⊗ₖ A i)))

theorem reverse_once (hy : ∀ i, IsFaithfulState (Y i))
    (G : Exact (copies Y p) (copies X q)) (F : Cross aux X Y n m k) :
    Feasible aux X n (q * (m / p)) k := by
  have g := drop hy (Nat.mul_div_le m p)
  have r := repeat_exact hy G (m/p)
  refine ⟨F.1, ?_⟩
  rcases F.2 with f | ⟨ha,a,A,hA,f⟩
  · exact Or.inl (chain (chain f g) r)
  · have id : Exact A A := ⟨CPTPMap.id _,fun i => CPTPMap.id_apply _⟩
    exact Or.inr ⟨ha,a,A,hA,chain (chain f (exact_kron g id)) (exact_kron r id)⟩

theorem loss_after_reverse (hp : 0 < p) (lo : q*m ≤ p*n) (hi : p*n ≤ q*m + D) :
    q * (m / p) ≤ n ∧ n - q * (m / p) ≤ D + q := by
  have l : p * (q*(m / p)) ≤ p*n := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left q (Nat.mul_div_le m p)).trans lo
  refine ⟨Nat.le_of_mul_le_mul_left l hp, ?_⟩
  have r := Nat.mul_le_mul_left q (Nat.mod_lt m hp).le
  have w : p*n ≤ p * (q*(m / p) + (D+q)) := by
    calc
      p*n ≤ q*m + D := hi
      _ = q*(p*(m / p)) + q*(m%p) + D := by
        rw [← Nat.left_distrib,Nat.div_add_mod]
      _ ≤ q*(p*(m / p)) + q*p + p*D :=
        Nat.add_le_add (Nat.add_le_add_left r _) (Nat.le_mul_of_pos_left D hp)
      _ = _ := by ring
  have s := Nat.le_of_mul_le_mul_left w hp
  omega

def Uniform (X : Fin h → Space d) (aux : Bool) (e : ℕ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, m ≤ n →
    c * (max 1 ((m:ℝ) / (((n-m:ℕ):ℝ)+1)^3))^e ≤ (cost aux X n m : ℝ) ∧
    (cost aux X n m : ℝ) ≤ C * ((m:ℝ)+1)^e

theorem bounded_loss {e : ℕ} (U : Uniform X aux e) (D : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, m ≤ n → n-m ≤ D →
    c * ((n:ℝ)+1)^e ≤ (cost aux X n m : ℝ) ∧
    (cost aux X n m : ℝ) ≤ C * ((n:ℝ)+1)^e := by
  obtain ⟨c,C,hc,hC,h⟩ := U
  let L : ℝ := ((D:ℝ)+1)^3 + ((D:ℝ)+1)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨c / L^e,C,by positivity,hC,fun n m le hd => ⟨?_,?_⟩⟩
  · let b := (((n-m:ℕ):ℝ)+1)^3
    let r := max 1 ((m:ℝ) / b)
    have r1 : 1 ≤ r := le_max_left _ _
    have bp : 0 < b := by unfold b; positivity
    have m1 : (m:ℝ) ≤ r * b := (div_le_iff₀ bp).mp (le_max_right _ _)
    have b1 : b ≤ ((D:ℝ)+1)^3 := by unfold b; gcongr
    have n1 : (n:ℝ) ≤ (m:ℝ) + D := by exact_mod_cast (show n ≤ m + D by omega)
    have n2 : (n:ℝ)+1 ≤ r * L := by
      unfold L
      rw [mul_add]
      exact (show (n:ℝ)+1 ≤ m + ((D:ℝ)+1) by linarith).trans
        (add_le_add (m1.trans (mul_le_mul_of_nonneg_left b1 (by linarith)))
          (le_mul_of_one_le_left (by positivity) r1))
    apply le_trans _ (h n m le).1
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n2 e) hc.le
  · apply le_trans (h n m le).2
    gcongr

theorem window_lower {e : ℕ} (U : Uniform X aux e) (hy : ∀ i, IsFaithfulState (Y i))
    (hp : 0 < p) (G : Exact (copies Y p) (copies X q)) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
      Cross aux X Y n m k → c * ((n:ℝ)+1)^e ≤ k := by
  obtain ⟨c,_,hc,_,h⟩ := bounded_loss U (D+q)
  refine ⟨c,hc,fun n m k l r F => ?_⟩
  obtain ⟨le,hd⟩ := loss_after_reverse hp l r
  exact (h n _ le hd).1.trans (Nat.cast_le.mpr (cost_le (reverse_once hy G F)))

theorem width_zero (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h) {t : ℕ}
    (ht : 0 < t) (B : ∀ m, OrderedBlocks X m (exponent X a) t)
    (comm : ∀ Z ∈ hull (generators X a), ∀ U ∈ hull (generators X a), Z*U = U*Z)
    (aux : Bool) (le : m ≤ n) : cost aux X n m = 1 := by
  have hp := (peak_zero_iff _).mpr comm
  have he : exponent X a = 0 := by rw [exponent,hp]
  have b := ordered_upper aux hx le ht (B m)
  rw [he,pow_zero,pow_zero,one_mul] at b
  exact Nat.le_antisymm b (optimal aux hx le).1

theorem conditional_window (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    {t : ℕ} {R : ℝ} (ht : 0 < t) (hr : 0 < R)
    (B : ∀ m, OrderedBlocks X m (exponent X a) t)
    (T : ∀ n m, 0 < m → m ≤ n → TestInput aux X n m (exponent X a) R)
    (hy : ∀ i, IsFaithfulState (Y i)) (hp : 0 < p)
    (G : Exact (copies Y p) (copies X q)) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
      Cross aux X Y n m k → c * ((n:ℝ)+1)^(exponent X a) ≤ k :=
  window_lower (uniform_bounds aux hx a ht hr B T) hy hp G D

end LieMemory
