import AcoFRoot
import AcoFBlock

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

omit [Fintype I] [Fintype J] in
theorem f_diag_kron (m : I → ℝ) (r : J → ℝ) :
    FDiag (fun z : I × J => m z.1 * r z.2) = FDiag m ⊗ₖ FDiag r := by
  simp only [Matrix.diagonal_kronecker_diagonal,Complex.ofReal_mul]

theorem f_kron {X : Bool → Sq I} {S : Bool → Sq J} (m : I → ℝ) (r : J → ℝ)
    (hx : X true = FDiag m * X false * FDiag m)
    (hs : S true = FDiag r * S false * FDiag r) :
    X true ⊗ₖ S true = FDiag (fun z : I × J => m z.1*r z.2) * (X false ⊗ₖ S false) *
      FDiag (fun z : I × J => m z.1*r z.2) := by
  rw [hx,hs,f_diag_kron,mul_kronecker_mul,mul_kronecker_mul]

theorem f_joint {X Y : Bool → Sq I} (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : X true = FDiag m * X false * FDiag m)
    (hy : Y true = FDiag m * Y false * FDiag m)
    (hp : (X false).PosDef) (he : ∀ i, X false i i = Y false i i)
    (S : Bool → Sq J) (r : J → ℝ) (hr : ∀ i, 0 < r i)
    (hs : (S false).PosDef) (ha : S true = FDiag r * S false * FDiag r)
    (h : Exact (fun i => X i ⊗ₖ S i) (fun i => Y i ⊗ₖ S i))
    (x y : I) (i j : J) (hu : Y false x y ≠ 0) (hv : S false i j ≠ 0) :
    ∃ a b u v, X false a b ≠ 0 ∧ S false u v ≠ 0 ∧
      m x * r i = m a * r u ∧ m y * r j = m b * r v := by
  have hd (z : I × J) : (X false ⊗ₖ S false) z z = (Y false ⊗ₖ S false) z z := by
    simp only [kroneckerMap_apply,he]
  obtain ⟨⟨a,u⟩,⟨b,v⟩,hn,hr',hl'⟩ := f_match (X := fun i => X i ⊗ₖ S i)
    (Y := fun i => Y i ⊗ₖ S i) (fun z => m z.1*r z.2)
    (fun _ => mul_pos (hm _) (hr _)) (f_kron m r hx ha) (f_kron m r hy ha)
    (hp.kronecker hs) hd h (x,i) (y,j) (mul_ne_zero hu hv)
  have hw : X false a b * S false u v ≠ 0 := hn
  exact ⟨a,b,u,v,left_ne_zero_of_mul hw,right_ne_zero_of_mul hw,hr',hl'⟩

theorem f_catalyst {X Y : Bool → Sq I} (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : X true = FDiag m * X false * FDiag m)
    (hy : Y true = FDiag m * Y false * FDiag m)
    (hp : (X false).PosDef) (he : ∀ i, X false i i = Y false i i)
    {d : ℕ} (h : CatalyticDim X Y d) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : J → ℝ) (S : Sq J),
      Fintype.card J ≤ d ∧ (∀ i, 0 < r i) ∧ (∀ i, S i i ≠ 0) ∧
      ∀ x y i j, Y false x y ≠ 0 → S i j ≠ 0 →
        ∃ a b u v, X false a b ≠ 0 ∧ S u v ≠ 0 ∧
          m x * r i = m a * r u ∧ m y * r j = m b * r v := by
  obtain ⟨G,hf,hd,K,hcard,hk,hR,hΦ⟩ := h
  obtain ⟨J,jf,jd,jn,T,hJ,ht,hk₁,hk₂⟩ := f_compress hk hR
  obtain ⟨r,S,hr,hs,ha,ht₁,ht₂⟩ := f_rebase T ht
  have h₁ := exact_trans hk₁ ht₁
  have h₂ := exact_trans ht₂ hk₂
  have h := exact_trans (exact_kron (exact_id X) h₂)
    (exact_trans hΦ (exact_kron (exact_id Y) h₁))
  exact ⟨J,jf,jn,r,S false,hJ.trans hcard.le,hr,fun _ => hs.diag_pos.ne',
    f_joint m hm hx hy hp he S r hr hs ha h⟩

end ArithmeticCriticalObstruction
