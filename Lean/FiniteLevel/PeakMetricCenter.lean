import PeakBareCurrent
import SpatialForce
/-!
# The principal alias stays at zero for a small character shift landing on zero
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

lemma shift_freq_neg (p : Mode M) (i : Axis) (hp : ‖momenta p i‖ ≤ 1) :
    freq (-p) i = -freq p i := by
  have b : freq p i ≠ Real.pi := by
    unfold momenta at hp
    rw [Complex.norm_real,Real.norm_eq_abs] at hp
    linarith only [le_abs_self (freq p i),hp,Real.pi_gt_three]
  unfold freq at b
  rw [freq,AddChar.neg_apply,p.map_neg_eq_inv,Complex.arg_inv,if_neg b]
  rfl

theorem central_shift (X : Datum) {a : Mode X.grid} (h₀ : X.q+a = 0)
    (g : Along a X.dir ζ) (sm : ‖ζ‖ ≤ 1) (i : Axis) : X.v ζ i = 0 := by
  have e : freq X.q i = -freq a i := by
    rw [eq_neg_of_add_eq_zero_left h₀]
    exact shift_freq_neg _ _ (by rw [g i]; exact (eps_le X.dir i ζ).trans sm)
  have b : idx central i = 0 := by fin_cases i <;> rfl
  rw [Datum.v,Schur.Window.line,← g i]
  simp [Cells.lifted,b,e,momenta,neg_div]

#print axioms central_shift

end YMCS.Peak.Lattice
