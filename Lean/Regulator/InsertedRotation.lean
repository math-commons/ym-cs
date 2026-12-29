import JointRotation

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

variable [LinearOrder (Free l M)]
    (base : Anchors s q C G) (k : 0 ≤ K) (x : AnalyticHistory.fits s.disk.data.pos X K)
    (acc : accepts s q R) (inv : Invariant D ρ X)
    (rot : aligned s q G R T B D hr a ht ρ)

include base k x acc a ht in
lemma test_decomposition (u : RealAngles M) (hu : Scalar.fitsUnit u)
    (Y : Modes l M) (p : allowedBall P Y) :
    exponent (input s q (G+inserted X R)) P univ (decorated external T (rebate s q) u) Y =
      highTest s q G T hr a ht u hu Y p +
      highTest s q (inserted X R) T hr a ht u hu Y p := by
  have f := add_sources s q base (inserted_bounds s q X R x k acc)
  exact (full_exponent s q _ f a.toTuning (background T u)
    (OutputRow.maps_ball T (reads_norm q T hr ht) u hu) Y p).trans (exponent_add _ _ _ _ _)

include base k x acc inv rot in
theorem pass_pairs : physicalPair s q (G+inserted X R) T B P ρ := by
  intro u v p
  obtain ⟨O,d,t⟩ := rot u v p
  refine ⟨O,fun Y e => ?_⟩
  obtain ⟨g,i⟩ := t Y e
  change _ = Complex.exp (exponent (input s q (G+inserted X R)) P univ
    (decorated external T (rebate s q) v) (turn O Y))
  rw [test_decomposition s q G X R T hr a ht base k x acc u p.1 Y e,
    test_decomposition s q G X R T hr a ht base k x acc v p.2.1 (turn O Y) (turned O e),
    Complex.exp_add,Complex.exp_add,i]
  exact congrArg (_ * ·) (congrArg Complex.exp
    (same_insert s q X R acc _ _ _ _ D ρ inv P.t _ _ _ _ g d))

end
end YMCS.Torus.Vacuum.Slice.TwoFields
