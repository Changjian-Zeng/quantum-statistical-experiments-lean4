import NobBalFrame
import NobBalAggregate
import NobBalExpansion

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T K E F X Y S J : Type} [Fintype T] [Fintype K] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype S] [DecidableEq S] [Fintype J] {C L : J → Type}
  [∀ j, Fintype (C j)] [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]

theorem balance_columns [Nonempty T] [Nonempty K] [Nonempty J]
      (U : T → Matrix F E ℂ) (W : T → K → Matrix Y X ℂ)
    (R : ∀ j, C j → L j → Matrix Y (Y × S) ℂ)
    (B : T → K → T → K → ∀ j, Sq (L j))
    (D : Sq E) (G : Submodule ℂ (Matrix Y (E × X × S) ℂ))
    {θ η r : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : ((1-θ:ℝ):ℂ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖D-1‖ ≤ η) (hd' : Dᴴ = D)
    (hW : ∀ a, ∑ k, (W a k)ᴴ * W a k = 1)
    (hR : ∀ j, ∑ c, ∑ u, (R j c u)ᴴ * R j c u = 1)
    (hB : ∀ a k b l, (∑ j, ∑ c, ∑ u, ∑ v, B a k b l j u v • ((R j c u)ᴴ * R j c v)) =
      (W a k * (W b l)ᴴ) ⊗ₖ (1:Sq S))
    (hb : ∀ a k b l j, ‖B a k b l j‖ ≤ r)
    (hc : 2*(θ+η)*Fintype.card T * Fintype.card K * Fintype.card J * r ≤ 1)
    (hg : ∀ p j c i, balLast U W R p j c i ∈ G) :
    ∃ M : CPMap (E × X × S) Y, M.krausSum = D ⊗ₖ (1:Sq (X × S)) ∧
      ∀ k, M.kraus k ∈ G := by
  obtain ⟨H,hH,hH'⟩ := bal_frame U D hθ ht hl hu hd
  let A := ∑ a, (U a)ᴴ * U a
  have ha : Aᴴ = A := by simp only [A,Matrix.conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose]
  refine bal_aggregate G (balLast U W R)
    (fun p q j => H p.1 q.1 ⊗ₖ B p.1 p.2 q.1 q.2 j) hg ?_ _ (A ⊗ₖ (1:Sq (X × S)))
    (by rw [conjTranspose_kronecker,hd',conjTranspose_one])
    (by rw [conjTranspose_kronecker,ha,conjTranspose_one])
    (bal_expand_diag U W R hW hR) ?_
  · rintro ⟨a,k⟩ ⟨b,l⟩ j
    have hx := (bal_kron_norm (H a b) (B a k b l j)).trans
      (mul_le_mul (hH a b) (hb a k b l j) (norm_nonneg _)
        ((norm_nonneg _).trans (hH a b)))
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    rw [Fintype.card_prod,Nat.cast_mul]
    convert hc using 1
    ring
  rw [bal_expand_cross U W R B H hW hB,hH']
  ext x y
  simp only [A,kroneckerMap_apply,Matrix.sub_apply,sub_mul]

end NonorthogonalBalancing
