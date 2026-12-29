import PeakWorkFourth
/-!
# A strictly negative leading term with explicit quartic and mesh costs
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

def meshCost (R K L b : ℝ) :=
  6*K*variationCost R L b + 2*errorCost R (1+2*K) L

def flatAction (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h : ℝ) (U : Field M) :=
  h * quadratic P h (dual U h)

theorem SymmetricForm.even_le (f : SymmetricForm P h) (p : Matched P paths K)
    (s₀ : LocalProbe V o h R) (v₀ : SmoothProbe U h L V) (cap : Cap U h)
    (link : LinkCap U h b) (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R)
    (hl : 0 ≤ L) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (neg : Negative U h t (curlCost K) V) (ha : |a| ≤ 1) :
    evenChange P h a U V ≤ -t*a^2 + fourthCost R K*a^4 + meshCost R K L b*h := by
  have u := f.even (p.coefficients hh) s₀ v₀ cap hh sm hr ha hl (by positivity)
  have e := mul_le_mul_of_nonneg_left (f.leading p s₀ v₀ cap link hh sm hr hl hb hk neg)
    (sq_nonneg a)
  have d := mul_le_mul_of_nonneg_left (p.fourth s₀ v₀ hh sm hr hk)
    (by positivity : 0 ≤ a^4)
  have v := volumeCost_pos hr
  have z : 0 ≤ 6*K*variationCost R L b*h := by unfold variationCost; positivity
  have ap := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,one_pow] at ap
  unfold meshCost
  linarith only [u,e,d,mul_le_mul_of_nonneg_right ap z]

lemma flat_even (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h a : ℝ)
    (U : Field M) (V : Axis → Sections M) :
    flatAction P h (twist U (a*h) V) + flatAction P h (twist U (-a*h) V)
      - 2*flatAction P h U = h * evenChange P h a U V := by
  unfold flatAction evenChange
  ring

#print axioms SymmetricForm.even_le
#print axioms flat_even

end YMCS.Peak.Lattice
