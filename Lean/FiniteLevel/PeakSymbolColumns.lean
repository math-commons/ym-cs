import PeakSymbolDiff
/-!
# Columns and wedge differences for real fields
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
lemma wave_zero (v : Lattice.Uniform M) : waveMap (fun _ => 0) v = 0 := by
  funext y
  simp [waveMap_at,rowCoef]

lemma wave_sum (f : Axis → Mode M → ℂ) (v : Lattice.Uniform M) :
    waveMap (fun p => ∑ j, f j p) v = ∑ j, waveMap (f j) v := by
  funext y
  simp only [Finset.sum_apply,waveMap_at]
  rw [sum_comm (s:=univ (α:=Axis))]
  refine sum_congr rfl fun x _ => ?_
  simp only [rowCoef,mul_sum]
  rw [sum_comm,sum_div,Complex.re_sum,sum_smul]

lemma wave_unit (φ : Mode M → ℂ) (F : Axis → Lattice.Uniform M) (j : Axis) :
    (∑ i, waveMap (fun p => φ p * Schur.Window.unit i j) (F i)) = waveMap φ (F j) := by
  rw [sum_eq_single j]
  · simp [Schur.Window.unit]
  · intro i _ hi
    simp only [Schur.Window.unit,if_neg (Ne.symm hi),mul_zero,wave_zero]
  simp

theorem wave_wedge (φ : Mode M → ℂ) (F : Axis → Lattice.Uniform M) (i j : Axis) :
    (∑ a, waveMap (fun p => φ p * wedge (Schur.k p) (Schur.Window.unit a) i j) (F a)) =
      waveMap φ (delta i (F j) - delta j (F i)) := by
  simp only [wedge,mul_sub,← mul_assoc,wave_sub,sum_sub_distrib,wave_unit,wave_diff,wave_delta]

#print axioms wave_sum
#print axioms wave_wedge

end YMCS.Peak.Lattice
