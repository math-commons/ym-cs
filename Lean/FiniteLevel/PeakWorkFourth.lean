import PeakWorkMixed
/-!
# The quadratic and quartic coefficients have one-sided prices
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

def fourthCost (R K : ℝ) := 12*(1+2*K)*volumeCost R
def curlCost (K : ℝ) := 3*(1+2*K)

lemma curlCost_pos (hk : 0 ≤ K) : 0 ≤ curlCost K := by unfold curlCost; positivity

theorem Matched.fourth (p : Matched P paths K)
    (s₀ : LocalProbe V o h R) (v₀ : SmoothProbe U h L V)
    (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R) (hk : 0 ≤ K) :
    form P h (squareFace V) (squareFace V) ≤ fourthCost R K := by
  have e (i : Axis) : ‖squareFace V i‖ ≤ 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (v₀.square_size i)
  have z := pairing_bound hh (by positivity : 0 ≤ (1+2*K)*2)
    (F:=P (squareFace V)) (fun i => ((p.coefficients hh) i).sup_bound e)
    (s₀.bracket_price v₀ hh sm hr)
  exact (le_abs_self _).trans (z.trans_eq (by unfold fourthCost; ring))

theorem Matched.linear (p : Matched P paths K) (hh : 0 < h) (hk : 0 ≤ K)
    (U : Field M) (V : Axis → Sections M) :
    form P h (linearFace U h V) (linearFace U h V) ≤
      curlCost K * (h^3*Shift.exterior h (transport U) V) := by
  rw [← linear_energy hh]
  exact (p.coefficients hh).form_bound hh (by positivity) _

theorem SymmetricForm.leading (f : SymmetricForm P h) (p : Matched P paths K)
    (s₀ : LocalProbe V o h R) (v₀ : SmoothProbe U h L V) (cap : Cap U h)
    (link : LinkCap U h b) (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R)
    (hl : 0 ≤ L) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (neg : Negative U h t (curlCost K) V) :
    form P h (linearFace U h V) (linearFace U h V) + 2*form P h (dual U h) (squareFace V) ≤
      -t + 6*K*variationCost R L b*h := by
  unfold Negative at neg
  linarith only [p.linear hh hk U V,f.mixed p s₀ v₀ cap link hh sm hr hl hb,neg]

#print axioms Matched.fourth
#print axioms Matched.linear
#print axioms SymmetricForm.leading

end YMCS.Peak.Lattice
