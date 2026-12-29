import PeakSymbolIdentity
import PositionPair
/-!
# From real angular slots to a single color pairing on links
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

variable {φ ψ : Mode M → ℂ} {v₀ w₀ : Lattice.Uniform M}
def colors (v : Space M) (i : Axis) : Lattice.Uniform M :=
  fun x => WithLp.toLp 2 (v (x,i))

lemma component_real (v : Space M) (x : Site M) (i k : Axis) :
    Vacuum.components (vel v) k x i = (v (x,i) k:ℂ) := color_algebra _ _

lemma link_colors (v : Space M) (x y : Site M) (i j : Axis) (z : ℂ) :
    (∑ k, β * (Vacuum.components (vel v) k y j * conj (Vacuum.components (vel v) k x i) * z).re) =
      β * ⟪z.re • colors v j y,colors v i x⟫ := by
  rw [real_inner_smul_left,PiLp.inner_apply,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [colors,WithLp.ofLp_toLp,Real.inner_apply,component_real,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

lemma force_link (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (x : Site M) (i : Axis) :
    ⟪actionForce C F i x,F i x⟫ =
      ∑ e : Site M × Axis, ⟪(Schur.Window.kernel C (e.1-x) i e.2).re • F e.2 e.1,F i x⟫ := by
  rw [action_at,Fintype.sum_prod_type]
  simp only [sum_inner]
  rw [sum_comm]

#print axioms component_real
#print axioms link_colors
#print axioms force_link

end YMCS.Peak.Lattice
