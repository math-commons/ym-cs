import HighCut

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

abbrev LiftRows (l : ℕ+) (M : Shape) (J : Type) :=
  Link.Letter (fine l M) → Mixed l M J
variable (X : Family (fine l M)) (R : LiftRows l M J)

def accepts (R : LiftRows l M J) :=
  ∀ i, cost (w (mark q) s.disk.data.pos.le {locate (tail i)}) (R i) ≤ 1

def inserted (X : Family (fine l M)) (R : LiftRows l M J) : Source l M J :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun x => strip 0 (subst (X x) R)) (fun _ => 0))

theorem inserted_bounds (h : AnalyticHistory.fits s.disk.data.pos X C)
    (c : 0 ≤ C) (w : accepts s q R) :
    Anchors s q C (inserted X R) := by
  constructor
  · intro i
    rcases i with i|x|i
    · exact (zeroCost _).le.trans c
    · have a := AbsoluteComposition.move (mark q) s.disk.data.pos.le (locate ∘ tail)
        s.disk.data.pos.le {locate x} id (X x) R (fun _ _ => le_rfl) w
      rw [Set.image_id] at a
      exact (strip_bound _ _ _).trans (a.trans (h x))
    · exact (zeroCost _).le.trans c
  intro i n t
  rcases i with i|x|i
  · exact map_zero (projection n)
  · change entry n (strip 0 _) = _
    change deg (high n) ≤ 0 at t
    rw [strip_coeff,if_neg (not_lt.mpr t)]
  · exact map_zero (projection n)

theorem add_sources {D : ℝ} {F G : Source l M J}
    (a : Anchors s q D F) (b : Anchors s q C G) :
    Anchors s q (D+C) (F+G) := by
  constructor
  · exact fun i => (addCost _ _ _).trans (add_le_add (a.price i) (b.price i))
  intro i n h
  simp [AbsoluteSeries.add,a.starts _ _ h,b.starts _ _ h]

end
end YMCS.Torus.Vacuum.Slice.TwoFields
