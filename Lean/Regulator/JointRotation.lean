import InsertedPairs

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link

variable (X : Family (fine l M)) (R : LiftRows l M J)
    (T : J → Series (Link.Letter M)) (B : Domain M) (D : Domain (fine l M))
    {K ρ r : ℝ} (hr : 0 < r) (a : Coarse.Ready s (C+K) P) (ht : readsOne q T hr)

abbrev Rotation (l : ℕ+) (M : Shape) := Free l M → Colour.Triple ≃ₗᵢ[ℝ] Colour.Triple
def turn (O : Rotation l M) (Y : Modes l M) : Modes l M := fun i => O i (Y i)
def allowedBall (P : Parameters) (Y : Modes l M) := ∀ i, ‖Y i‖ ≤ P.δ/P.t
lemma turned (O : Rotation l M) {Y : Modes l M} (h : allowedBall P Y) :
    allowedBall P (turn O Y) := by
  intro i
  rw [turn,LinearIsometryEquiv.norm_map]
  exact h i

def readInput (u : RealAngles M) (hu : Scalar.fitsUnit u) (Y : Modes l M) (p : allowedBall P Y) :=
  point (atSource s P Y) (background T u) (atSource_small s P Y p a.toTuning)
    (OutputRow.maps_ball T (reads_norm q T hr ht) u hu)

def readBase (u : RealAngles M) (hu : Scalar.fitsUnit u) :=
  point (0 : Slot l M → ℝ) (background T u) (by simp)
    (OutputRow.maps_ball T (reads_norm q T hr ht) u hu)

def highTest (u : RealAngles M) (hu : Scalar.fitsUnit u)
    (Y : Modes l M) (p : allowedBall P Y) :=
  exponentAt G P.t (combined (atSource s P Y) (background T u))
    (joint_unit (atSource_small s P Y p a.toTuning)
      (OutputRow.maps_ball T (reads_norm q T hr ht) u hu))

/-- The rotation need be exhibited only for the fixed source and
the mixed fields. The inherited interaction is absent here. -/
def aligned (ρ : ℝ) : Prop :=
  ∀ u v (p : Related B ρ u v), ∃ O : Rotation l M,
    transports R D ρ (readBase q T hr ht u p.1) (readBase q T hr ht v p.2.1) ∧
    ∀ Y (e : allowedBall P Y),
      transports R D ρ (readInput s q T hr a ht u p.1 Y e)
        (readInput s q T hr a ht v p.2.1 (turn O Y) (turned O e)) ∧
      Complex.exp (highTest s q G T hr a ht u p.1 Y e) =
        Complex.exp (highTest s q G T hr a ht v p.2.1 (turn O Y) (turned O e))

end
end YMCS.Torus.Vacuum.Slice.TwoFields
