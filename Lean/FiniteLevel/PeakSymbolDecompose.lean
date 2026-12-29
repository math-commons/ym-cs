import PeakSymbolColumns
/-!
# The Schur force matrix is a sum over the three plaquette directions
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
def actionForce (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i : Axis) :=
  ∑ j, waveMap (fun p => Schur.Window.mat C p i j) (F j)

def faceMap (C : Schur.Cov M) (i j : Axis) :=
  waveMap (fun p => (multiplier C p i j:ℂ))

theorem matrix_columns (C : Schur.Cov M) (p : Mode M) (i j : Axis) :
    Schur.Window.mat C p i j = ∑ b, (multiplier C p b i:ℂ) * conj (Schur.k p b) *
      wedge (Schur.k p) (Schur.Window.unit j) b i := by
  by_cases e : p = 0
  · simp only [e,Schur.Window.mat,Schur.zero_k,Pi.zero_apply,map_zero,mul_zero,zero_mul]
  simp only [Schur.Window.mat,multiplier,if_neg e]

theorem decompose (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) (i : Axis) :
    actionForce C F i = ∑ b, deltaStar b
      (faceMap C b i (delta b (F i) - delta i (F b))) := by
  unfold actionForce
  simp only [matrix_columns,wave_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [faceMap,star_wave]
  exact wave_wedge _ _ _ _

#print axioms matrix_columns
#print axioms decompose

end YMCS.Peak.Lattice
