import PeakSymbolOperator
/-!
# Forward and backward differences multiply by paired lattice symbols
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
lemma coef_jump (x z : Site M) (φ : Mode M → ℂ) :
    rowCoef (x-z) φ - rowCoef x φ =
    rowCoef x (fun p => φ p * (p z-1)) := by
  rw [rowCoef,rowCoef,rowCoef,← sub_div,← sum_sub_distrib]
  refine congrArg (· / _) (sum_congr rfl fun p _ => ?_)
  rw [neg_sub,sub_eq_add_neg z x,p.map_add_eq_mul]
  ring

theorem jump_wave (φ : Mode M → ℂ) (v : Lattice.Uniform M) (z : Site M) :
    jump z (waveMap φ v) = waveMap (fun p => φ p * (p z-1)) v := by
  funext y
  rw [jump,waveMap_at,waveMap_at,waveMap_at,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_smul,← Complex.sub_re,← sub_sub,coef_jump]

lemma wave_delta (φ : Mode M → ℂ) (v : Lattice.Uniform M) (i : Axis) :
    waveMap φ (delta i v) = waveMap (fun p => φ p * Schur.k p i) v :=
  (wave_jump _ _ _).trans (jump_wave _ _ _)

lemma star_wave (φ : Mode M → ℂ) (v : Lattice.Uniform M) (i : Axis) :
    deltaStar i (waveMap φ v) = waveMap (fun p => φ p * conj (Schur.k p i)) v := by
  simp only [deltaStar,jump_wave,Schur.k,Cells.diffSymbol,map_sub,Cells.inv_char,map_one]

#print axioms coef_jump
#print axioms wave_delta
#print axioms star_wave

end YMCS.Peak.Lattice
