import PeakMetricRows
/-!
# The diagonal plaquette convolution reads exactly from the finite lists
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

def convolve (w : Site M → ℝ) (f : Lattice.Uniform M) : Lattice.Uniform M :=
  ∑ x, w x • slide x f

lemma convolve_at (w : Site M → ℝ) (f : Lattice.Uniform M) (y : Site M) :
    convolve w f y = ∑ x, w (x-y) • f x := by
  rw [convolve,Finset.sum_apply]
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ ?_
  intro x
  simp [slide]

def plaquetteMap (C : Schur.Cov M) :
    (Axis → Lattice.Uniform M) →ₗ[ℝ] (Axis → Lattice.Uniform M) where
  toFun F i := convolve (rowWeight C i) (F i)
  map_add' F G := by
    funext i y
    simp only [Pi.add_apply,convolve_at,smul_add,sum_add_distrib]
  map_smul' a F := by
    funext i y
    simp only [Pi.smul_apply,convolve_at,smul_sum,RingHom.id_apply]
    exact sum_congr rfl fun x _ => smul_comm _ _ _

theorem plaquette_reads (C : Schur.Cov M) (F : Axis → Lattice.Uniform M) :
    plaquetteMap C F = liftKernel (plaquettePaths C) (blank M) F := by
  funext i
  change convolve _ _ = _
  simp [liftKernel,plaquettePaths,taps,correction,List.map_map,Function.comp_def,tapAt,
    along_shortest,smul_sub,sum_sub_distrib,← sum_smul,row_one,one_smul]
  unfold convolve
  abel

#print axioms convolve_at
#print axioms plaquette_reads

end YMCS.Peak.Lattice
