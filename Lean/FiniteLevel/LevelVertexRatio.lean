import LevelVertexData
/-!
# Rescaling a physical coefficient to the enlarged complex ball
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
lemma ratio {x R b : ℝ} (hx : 0 < x) (ht : 0 < t) (hR : 0 < R)
    {p n : ℕ} (e : n = p+q) :
    ((t^q)⁻¹ * (5*δ/R)^n)*b =
      ((5*δ/x)^p * (5*(δ/t))^q) * (((R^n)⁻¹*b)*x^p) := by
  rw [e,pow_add (5*δ/R),pow_add R,div_pow,div_pow,div_pow,mul_pow,mul_pow,mul_pow,div_pow]
  field_simp

theorem cost (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (fixed : Fixed G q) (a : Label l M) :
    ‖c s t δ G a‖ ≤ price s t δ q * (‖coefficient s G a‖ * highRadius s ^ powerAt a) := by
  by_cases e : surplus a.val.1 = q
  · have g := positive_high s
    have h := highRadius_pos s
    rw [c,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),coefficient,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity),ratio h ht g (relations a).1,e,price]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_of_le_one (by positivity) ((div_le_one h).mpr cut) (show powerAt a ≠ 0 by have := power_pos a; omega)
  have j : entry a.val.2 (0 : HighSeries l M) = 0 := map_zero (projection _)
  simp [c,coefficient,fixed _ e,j]

#print axioms cost

end Vertex

end YMCS.Level.PureGuard
