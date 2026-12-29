import PeakMetricTravel
/-!
# A shortest path for each periodic translation, including the even antipode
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

def shortest (x : Site M) := straight (front x) (rear x)

theorem along_shortest (x : Site M) (v : Lattice.Uniform M) :
    along (direct (blank M)) (shortest x) v = slide x v := by
  rw [shortest,along_straight,ends_at]

theorem shortest_length (x : Site M) :
    ((shortest x).length:ℝ) = dist (locate x) (locate (0:Site M)) := by
  change _ = |(1:ℝ)| * YMCS.Ward.Path.length x 0
  simp only [abs_one,one_mul,YMCS.Ward.Path.length,Fin.sum_univ_three,YMCS.Ward.Path.offset,
    Pi.zero_apply,sub_zero,shortest,straight,front,rear,leg,backLeg,
    List.length_append,List.length_map,List.length_replicate]
  norm_cast
  omega

def tapAt (i : Axis) (w : Site M → ℝ) (x : Site M) : Tap Axis :=
  ⟨w x,shortest x,i⟩

def taps (i : Axis) (w : Site M → ℝ) :=
  univ.toList.map (tapAt i w)

lemma taps_moment (i : Axis) (w : Site M → ℝ) :
    pathMoment (taps i w) =
      ∑ x, |w x| * (dist (locate x) (locate (0:Site M))+1)^2 := by
  simp [taps,pathMoment,Function.comp_def,tapAt,shortest_length]

#print axioms along_shortest
#print axioms shortest_length
#print axioms taps_moment

end YMCS.Peak.Lattice
