import PeakMetricMatch
/-!
# Fourier multiplication on real color fields in position space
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
def waveMap (φ : Mode M → ℂ) (v : Lattice.Uniform M) :=
  convolve (fun x => (rowCoef x φ).re) v

lemma waveMap_at (φ : Mode M → ℂ) (v : Lattice.Uniform M) (y : Site M) :
    waveMap φ v y = ∑ x, (rowCoef (x-y) φ).re • v x := convolve_at _ _ _

lemma wave_sub (φ ψ : Mode M → ℂ) (v : Lattice.Uniform M) :
    waveMap (fun p => φ p - ψ p) v = waveMap φ v - waveMap ψ v := by
  funext y
  simp only [Pi.sub_apply,waveMap_at,rowCoef,mul_sub,sum_sub_distrib,sub_div,
    Complex.sub_re,sub_smul]

lemma wave_diff (φ : Mode M → ℂ) (v w : Lattice.Uniform M) :
    waveMap φ (v-w) = waveMap φ v - waveMap φ w := by
  funext y
  simp only [Pi.sub_apply,waveMap_at,smul_sub,sum_sub_distrib]

lemma wave_jump (φ : Mode M → ℂ) (v : Lattice.Uniform M) (z : Site M) :
    waveMap φ (jump z v) = jump z (waveMap φ v) := by
  funext y
  simp only [waveMap,convolve,jump,Finset.sum_apply,Pi.smul_apply,slide,smul_sub,sum_sub_distrib]
  simp only [add_right_comm y z]

#print axioms wave_sub
#print axioms wave_jump

end YMCS.Peak.Lattice
