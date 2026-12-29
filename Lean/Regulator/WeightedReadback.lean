import WeightedDiscrepancy

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow Scalar
open scoped Classical
noncomputable section

variable {H M : Shape} (S : Map H M) (x : Family H) (f : Family M)
    {u : RealAngles M} {v : RealAngles H}

def rowSum (x : Family H) (v : RealAngles H) := ∑ j, Scalar.value (x j) v

def ReadsPoint (S : Map H M) (u : RealAngles M) (v : RealAngles H) :=
  fitsUnit u ∧ fitsUnit v ∧ ∀ j, Scalar.value (S.rows j) u = (v j:ℂ)

theorem value_plus (p : ReadsPoint S u v) :
    dropped S x + rowSum (S.run x + f) u = rowSum x v + rowSum f u := by
  have a (y : Family M) : rowSum y u = total y (Scalar.realTest u p.1) := by
    simp only [rowSum,total,Scalar.read]
  have e := restore S x (Scalar.realTest u p.1)
  have b : oldAt S x (Scalar.realTest u p.1) = rowSum x v := by
    unfold oldAt rowSum
    exact sum_congr rfl fun j _ => (Scalar.read _ _ _).trans (follow S _ p.1 p.2.1 p.2.2)
  have g : rowSum (S.run x + f) u = rowSum (S.run x) u + rowSum f u := by
    simp only [a,total,Pi.add_apply,map_add,sum_add_distrib]
  rw [g,← add_assoc,a (S.run x),e,b]

theorem at_center (p : ReadsPoint S 0 0) (z : ∀ i, Scalar.value (x i) 0 = 0) :
    dropped S x = 0 := by
  have e := value_plus S x 0 p
  have a : rowSum (S.run x) 0 = 0 :=
    sum_eq_zero fun j _ => by rw [fromRow,Scalar.centered_trim]
  have b : rowSum x 0 = 0 := sum_eq_zero fun j _ => z j
  rw [add_zero,a,b,add_zero] at e
  rw [e,zero_add]
  exact sum_eq_zero fun _ _ => by rw [Pi.zero_apply,← Scalar.read _ _ p.1,map_zero]

end
end YMCS.AnalyticHistory
