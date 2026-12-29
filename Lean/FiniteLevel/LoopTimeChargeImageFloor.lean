import LoopTimeChargeBandPair
/-!
# Every sufficiently high character has norm bounded below on the full propagating space
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

open Transfer
lemma adjacent_inner (i n : ℕ) (x : E) :
    ⟪modeOp A i (n+1) x,modeOp A i (n+1) x⟫_ℂ -
      ⟪modeOp A i n x,modeOp A i (n+2) x⟫_ℂ = ⟪x,x⟫_ℂ := by
  have t (s : ℕ) : ContinuousLinearMap.adjoint (modeOp A i s) = modeOp A i s :=
    mode_adjoint A i s
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right
    (modeOp A i n),t,t,← inner_sub_right]
  change ⟪x,(modeOp A i (n+1) * modeOp A i (n+1) - modeOp A i n * modeOp A i (n+2)) x⟫_ℂ = _
  rw [op_determinant]
  rfl

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}


variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem image_floor (i : ℕ) (l : k ≤ m) (x : Transfer.support A.flow) :
    ‖(x:E)‖^2 ≤ 2 * ‖modeOp A i m x‖^2 := by
  have q := congrArg Complex.re (adjacent_inner A i m x)
  have u := Complex.abs_re_le_norm ⟪modeOp A i m x,modeOp A i (m+2) x⟫_ℂ
  have w := (abs_le.mp (u.trans (norm_inner_le_norm _ _))).1
  rw [op_stabilizes A h a v i (m:=m+1) (by omega),op_stabilizes A h a v i l] at w
  rw [Complex.sub_re] at q
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq,op_stabilizes A h a v i l] at q
  rw [← RCLike.re_to_complex] at w
  linarith

end Charge

#print axioms Charge.adjacent_inner
#print axioms Charge.image_floor

end YMCS.Torus.WilsonLoop.Time
