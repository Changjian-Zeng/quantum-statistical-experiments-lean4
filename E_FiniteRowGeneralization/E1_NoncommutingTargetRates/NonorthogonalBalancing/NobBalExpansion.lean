import NobBalPost

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T K E F X Y S J : Type} [Fintype T] [Fintype K] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype S] [DecidableEq S] [Fintype J] {C L : J → Type}
  [∀ j, Fintype (C j)] [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]

def balLast (U : T → Matrix F E ℂ) (W : T → K → Matrix Y X ℂ)
    (R : ∀ j, C j → L j → Matrix Y (Y × S) ℂ)
    (p : T × K) (j : J) (c : C j) (i : F × L j) : Matrix Y (E × X × S) ℂ :=
  balWire (U p.1) i.1 (R j c i.2 * (W p.1 p.2 ⊗ₖ (1:Sq S)))

omit [Fintype E] [DecidableEq E] [Fintype X] in
theorem bal_expand_diag   (U : T → Matrix F E ℂ) (W : T → K → Matrix Y X ℂ)
    (R : ∀ j, C j → L j → Matrix Y (Y × S) ℂ)
    (hW : ∀ a, ∑ k, (W a k)ᴴ * W a k = 1)
    (hR : ∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1) :
    (∑ p, ∑ j, ∑ c, ∑ i, (balLast U W R p j c i)ᴴ * balLast U W R p j c i) =
      (Fintype.card J : ℂ) • ((∑ a, (U a)ᴴ * U a) ⊗ₖ (1:Sq (X × S))) := by
  have step (a : T) (k : K) (j : J) :
      (∑ c, ∑ i, (balLast U W R (a,k) j c i)ᴴ * balLast U W R (a,k) j c i) =
        ((U a)ᴴ * U a) ⊗ₖ (((W a k)ᴴ * W a k) ⊗ₖ (1:Sq S)) := by
    rw [← bal_post_diag (R j) (W a k) (hR j),bal_sum_kron]
    exact Finset.sum_congr rfl fun c _ => bal_wire_diag (U a)
      (fun i => R j c i * (W a k ⊗ₖ (1:Sq S)))
  rw [Fintype.sum_prod_type]
  simp only [step,Finset.sum_const,card_univ,← Finset.smul_sum,← bal_sum_kron,
    ← bal_kron_sum,hW,one_kronecker_one,Nat.cast_smul_eq_nsmul]

omit [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq Y]
    [∀ j, DecidableEq (L j)] in
theorem bal_expand_cross   (U : T → Matrix F E ℂ) (W : T → K → Matrix Y X ℂ)
    (R : ∀ j, C j → L j → Matrix Y (Y × S) ℂ)
    (B : T → K → T → K → ∀ j, Sq (L j)) (H : T → T → Sq F)
    (hW : ∀ a, ∑ k, (W a k)ᴴ * W a k = 1)
    (hB : ∀ a k b l, (∑ j, ∑ c, ∑ u, ∑ v, B a k b l j u v • ((R j c u)ᴴ * R j c v)) =
      (W a k * (W b l)ᴴ) ⊗ₖ (1:Sq S)) :
    (∑ p : T × K, ∑ q : T × K, ∑ j, ∑ c,
      balPair (balLast U W R p j c) (balLast U W R q j c)
        (H p.1 q.1 ⊗ₖ B p.1 p.2 q.1 q.2 j)) =
      (∑ a, ∑ b, (U a)ᴴ * H a b * U b) ⊗ₖ (1:Sq (X × S)) := by
  have step (a : T) (k : K) (b : T) (l : K) :
      (∑ j, ∑ c, balPair (balLast U W R (a,k) j c) (balLast U W R (b,l) j c)
        (H a b ⊗ₖ B a k b l j)) =
      ((U a)ᴴ * H a b * U b) ⊗ₖ ((((W a k)ᴴ * W a k)*((W b l)ᴴ * W b l)) ⊗ₖ (1:Sq S)) := by
    rw [← bal_post_cross R (W a k) (W b l) (B a k b l) (hB a k b l),bal_sum_kron]
    apply Finset.sum_congr rfl
    intro j _
    rw [bal_sum_kron]
    exact Finset.sum_congr rfl fun c _ => bal_wire_pair (U a) (U b)
      (fun i => R j c i * (W a k ⊗ₖ (1:Sq S)))
      (fun i => R j c i * (W b l ⊗ₖ (1:Sq S))) (H a b) (B a k b l j)
  simp only [Fintype.sum_prod_type,step,bal_kron_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [← bal_sum_kron,← bal_kron_sum,← Matrix.mul_sum,← Matrix.sum_mul,hW,
    Matrix.one_mul,one_kronecker_one]

end NonorthogonalBalancing
