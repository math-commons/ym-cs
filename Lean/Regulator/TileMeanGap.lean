import TileRadial
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open scoped ComplexConjugate
variable [Fintype I] [Nonempty I]


/-- The spread price r is measured around a straight segment.
The normalization error gains a factor of the link radius. -/
theorem normalized_mean (F : I → SU) (s : A.val = Prediction.choose (barycenter F) B.val)
    (j : a ≤ 1/2) (p : ∀ i, op.d (F i) 1 ≤ a) (q : ∀ i, op.d (F i) B ≤ r)
    (c : Axis) :
    op.d A 1 ≤ 2*a ∧ op.d A B ≤ 2*r ∧
    |sinPart A c - expectation I (fun i => sinPart (F i) c)| ≤ 2*a*r := by
  let X := barycenter F
  have b : ‖X-B.val‖ ≤ r := average_straight B F q
  have u : ‖X-(1:SU).val‖ ≤ a := average_straight (1:SU) F p
  have e (g : SU) : |‖X‖-1| ≤ ‖X-g.val‖ := by
    simpa only [compact_unit] using abs_norm_sub_norm_le X g.val
  have k : 1/2 ≤ Prediction.size X := by
    rw [show X = barycenter F from rfl,size_norm]
    have h := abs_le.mp ((e 1).trans u)
    change 1/2 ≤ ‖X‖
    linarith
  have t := s
  change A.val = Prediction.choose X B.val at t
  rw [Prediction.choose,if_pos k] at t
  have y : op.d A 1 ≤ 2*a :=
    (project_or_straight X 1 A (by rw [Prediction.choose,if_pos k,t])).trans
      (mul_le_mul_of_nonneg_left u (by norm_num))
  refine ⟨y,(project_or_straight _ _ _ s).trans (mul_le_mul_of_nonneg_left b (by norm_num)),?_⟩
  have h : X = ‖X‖ • A.val := by
    rw [t,← show Prediction.size X = ‖X‖ from size_norm F,← Complex.coe_smul]
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (by linarith : Prediction.size X ≠ 0)) X).symm
  have g : |imag c A.val| ≤ 2*a := by
    have w := imag_le c (A.val-1)
    rw [map_sub,imag_one,sub_zero] at w
    exact w.trans y
  rw [← imag_mean]
  change |imag c A.val - imag c X| ≤ _
  rw [h]
  rw [map_smul,smul_eq_mul,abs_sub_comm,← sub_one_mul,abs_mul,mul_comm]
  exact mul_le_mul g ((e B).trans b) (abs_nonneg _) ((d_pos _ _).trans y)

end
end YMCS.Torus.Squares
