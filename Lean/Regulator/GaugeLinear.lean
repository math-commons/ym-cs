import GaugeAvoid
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

lemma lin_mul [Fintype I] (A : I → SU) (a : I → ℝ) (v : SU) :
    lin A a * v.val = lin (fun i => A i * v) a := by
  unfold lin
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i _ => smul_mul_assoc _ _ _

lemma lin_cast (A : Fin (k+1) → SU) (a : Fin (k+1) → ℝ) :
    lin A a = lin (fun i : Fin k => A i.castSucc) (fun i => a i.castSucc) +
      a (Fin.last k) • (A (Fin.last k)).val := Fin.sum_univ_castSucc _

lemma lin_cmp {A B : Fin k → SU} {a : Fin k → ℝ}
    (b : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (q : ∀ i, op.d (A i) (B i) ≤ s) :
    ‖lin A a - lin B a‖ ≤ k*s := by
  unfold lin
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (g := fun _ => s) (fun i _ => show
      ‖a i • (A i).val - a i • (B i).val‖ ≤ s by
        rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (b i).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (b i).2).trans (q i))

lemma remove_right (m : Block) (v : SU) : ‖m * v.val‖ = ‖m‖ :=
  CStarRing.norm_mul_coe_unitary _ (asUnitary v)

lemma large_last {A B : Fin k → SU} {a : Fin k → ℝ} {g v : SU}
    (b : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (q : ∀ i, op.d (A i) (B i * v) ≤ s)
    (p : ε ≤ ‖lin B a + t • g.val‖) :
    ε - k*s ≤ ‖lin A a + t • (g*v).val‖ := by
  rw [← remove_right _ v,add_mul,lin_mul,smul_mul_assoc] at p
  have h := lin_cmp b q
  have j := norm_sub_norm_le
    (lin (fun i => B i * v) a + t • (g*v).val) (lin A a + t • (g*v).val)
  rw [add_sub_add_right_eq_sub,norm_sub_rev] at j
  change ε ≤ ‖lin (fun i => B i * v) a + t • (g*v).val‖ at p
  linarith only [j,h,p]

end
end YMCS.Torus.GaugeCover
