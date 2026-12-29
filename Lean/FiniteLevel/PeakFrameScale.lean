import PeakFramePoint
import LevelTentRotate
/-!
# A tent gauge of radius the inverse square root of the chart size
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open Real

lemma tent_scale (hr : 0 < r) (sm : r ≤ 1/16) (wide : Wide M r 1) :
    ∃ n : ℕ, (∀ i, 4*n ≤ (M i).val) ∧ (6*(n:ℝ)+1)^2*r^2 ≤ 49*r ∧
      ∀ d : ℝ, n ≤ d → r ≤ (1+d)^2*r^2 := by
  let n := ⌊(√r)⁻¹⌋₊
  have hp : 0 < √r := by positivity
  have hq := sq_sqrt hr.le
  have hs : √r ≤ 1/4 := by nlinarith only [hq,sm]
  have y₀ : (n:ℝ)*√r ≤ 1 :=
    (le_div_iff₀ hp).mp (by rw [one_div]; exact Nat.floor_le (by positivity))
  have y₁ : 1 ≤ ((n:ℝ)+1)*√r :=
    (div_le_iff₀ hp).mp (by rw [one_div]; exact (Nat.lt_floor_add_one _).le)
  refine ⟨n,?_,?_,?_⟩
  · intro i
    have e := mul_le_mul_of_nonneg_right y₀ hp.le
    rw [mul_assoc,← sq,hq,one_mul] at e
    have u₀ : (4:ℝ)*n ≤ (M i).val := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [wide i,e,hs]
    exact_mod_cast u₀
  · have z : (6*(n:ℝ)+1)*√r ≤ 7 := by linarith only [hs,y₀]
    have k := pow_le_pow_left₀ (by positivity) z 2
    rw [mul_pow,hq] at k
    linarith only [mul_le_mul_of_nonneg_right k hr.le]
  intro d hd
  have e : 1 ≤ (1+d)*√r := by
    linarith only [y₁,mul_le_mul_of_nonneg_right hd hp.le]
  have k := pow_le_pow_left₀ zero_le_one e 2
  rw [mul_pow,hq] at k
  linarith only [mul_le_mul_of_nonneg_right k hr.le]

#print axioms tent_scale

end YMCS.Peak.Lattice
