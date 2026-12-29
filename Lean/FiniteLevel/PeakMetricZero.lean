import PeakMetricCenter
/-!
# The plaquette multiplier has canonical value one at zero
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

open YMCS.FourierMinimum
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
open YMCS.Torus.Schur.Window
open YMCS.Ward.Path
open scoped ComplexConjugate
variable {C : Schur.Cov M} {β τ : ℝ} {p : Mode M} {ζ : ℂ}

lemma metric_origin (X : Datum) (τ : ℝ) (h : ∀ i, X.v ζ i = 0) (i j : Axis) :
    X.metric τ ζ i j = 1 := by
  have t₀ : AliasStrip.t 0 = 0 := by norm_num [AliasStrip.t]
  have d₀ : AliasStrip.digit X.n.val 0 = 1 := by
    simp [AliasStrip.digit,AliasStrip.u]
  simp [Datum.metric,Datum.num,Datum.lead,Datum.ratio,Datum.den,Datum.mass,Datum.tile,h,t₀,d₀]

def multiplier (C : Schur.Cov M) (p : Mode M) (i j : Axis) : ℝ :=
  if p = 0 then 1 else FourierMinimum.face (Schur.h C p) (Schur.k p) i j

theorem shifted_metric (X : Datum) {a : Mode X.grid} {D : Schur.Cov X.grid}
    (hc : Schur.Positive D) (f : X.Realizes τ D)
    (g : Along a X.dir ζ) (sm : ‖ζ‖ ≤ 1) (d : X.den τ ζ ≠ 0) (i j : Axis) :
    X.metric τ ζ i j = (multiplier D (X.q+a) i j : ℂ) := by
  by_cases p : X.q+a = 0
  · rw [metric_origin X τ (central_shift X p g sm),multiplier,if_pos p,Complex.ofReal_one]
  rw [multiplier,if_neg p]
  exact X.metric_mesh τ hc f g p d i j

#print axioms metric_origin
#print axioms shifted_metric

end YMCS.Peak.Lattice
