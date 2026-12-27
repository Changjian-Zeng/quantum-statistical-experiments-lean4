import CbsBase

namespace CriticalBlockStructure
open QuantumCommon

variable {F : ℕ → ℕ → Prop} {a b : ℕ}

private theorem least_loss (hs : BlockStable F) (b : ℕ) (r : Fin a) :
    ∃ u v, F u v ∧ u % a = r.val ∧
      ∀ n m, F n m → n % a = r.val → b*u - a*v ≤ b*n - a*m := by
  classical
  let P := fun d : ℕ => ∃ n m, F n m ∧ n % a = r.val ∧ d = b*n - a*m
  have hex : ∃ d, P d :=
    ⟨_, r.val, 0, hs.empty _, Nat.mod_eq_of_lt r.isLt, rfl⟩
  obtain ⟨u, v, huv, hur, hd⟩ := Nat.find_spec hex
  refine ⟨u, v, huv, hur, ?_⟩
  intro n m hf he
  rw [← hd]
  exact Nat.find_min' hex ⟨n, m, hf, he, rfl⟩

private theorem same_residue {u n : ℕ} (hu : u ≤ n) (he : u % a = n % a) :
    ∃ q, n = u + q*a := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right (c := a) hu)
  refine ⟨q, ?_⟩
  have e := Nat.mod_add_div n a
  rw [hq, Nat.mul_add, ← he, ← Nat.add_assoc, Nat.mod_add_div, Nat.mul_comm a q] at e
  exact e.symm

private theorem repeated (hs : BlockStable F) (hf : F a b) {u v : ℕ} (huv : F u v)
    (q : ℕ) : F (u + q*a) (v + q*b) := by
  induction q with
  | zero => simpa using huv
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hs.add ih hf

private theorem loss_bound (hp : Peak F a b) {n m y : ℕ}
    (hy : F n y) (hm : F (n+a) m)
    (h : b*n - a*y ≤ b*(n+a) - a*m) : m ≤ y + b := by
  have h₁ := hp.2.2.2 _ _ hy
  have h₂ := hp.2.2.2 _ _ hm
  apply Nat.le_of_mul_le_mul_left _ hp.1
  rw [Nat.mul_add, Nat.mul_comm a b]
  rw [Nat.mul_add] at h₂ h
  omega

/-- In each residue class the least loss is attained at a finite length.
Beyond their common bound, one critical step can be removed. -/
theorem peak_step (hs : BlockStable F) (hp : Peak F a b) :
    ∃ N, ∀ n m, N ≤ n → F (n+a) m → m ≤ b ∨ F n (m-b) := by
  classical
  choose u v hF hmod hmin using least_loss (a := a) hs b
  refine ⟨Finset.univ.sup u, ?_⟩
  intro n m hn hm
  let r : Fin a := ⟨n % a, Nat.mod_lt n hp.1⟩
  have hu : u r ≤ n := (Finset.le_sup (f := u) (Finset.mem_univ r)).trans hn
  obtain ⟨q, hq⟩ := same_residue hu (hmod r)
  have hy : F n (v r + q*b) := by
    rw [hq]
    exact repeated hs hp.2.2.1 (hF r) q
  have he : b*n - a*(v r + q*b) = b*u r - a*v r := by
    rw [hq, Nat.mul_add, Nat.mul_add, show b*(q*a) = a*(q*b) by ring,
      Nat.add_sub_add_right]
  have hl := hmin r (n+a) m hm (Nat.add_mod_right n a)
  have h := loss_bound hp hy hm (he.trans_le hl)
  exact Or.inr (hs.down hy (by omega))

end CriticalBlockStructure
