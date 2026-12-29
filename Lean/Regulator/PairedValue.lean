import GaugeBall

open Matrix Filter Finset
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
open AbsoluteSeries AbsoluteComposition Evaluation Scalar
noncomputable section
variable {M : Shape}

open AnalyticHistory
variable {X K ι : Type*} [Fintype ι] [DecidableEq K]
    (D : K → Series X) (b : ι → K) (R : ι → Series X)

theorem paired {u w : X → ℝ} (hu : fitsUnit u) (hw : fitsUnit w)
    (dd : ∀ y, value (D y) u = value (D y) w)
    (rr : ∀ x, value (R x) u = value (R x) w) (y : K) :
    value (fresh D b R y) u = value (fresh D b R y) w := by
  simp only [← read u _ hu,← read w _ hw,fresh]
  apply add_left_cancel (a := entry 0 (raw D b R y))
  rw [test_trim,test_trim]
  simp only [raw,map_add,map_sum]
  simp only [read,dd,rr]

theorem in_germ (ρ : ℝ) (S : ι → Series (Letter M)) (all : ∀ i, Gauge (S i) ρ) (c : SU) :
    ∀ᶠ p : Frames M × Field M in 𝓝 ((fun _ => c),1), ∀ i,
      value (S i) (angular ρ (rotate p.1 p.2)) = value (S i) (angular ρ p.2) :=
  eventually_all.mpr fun i => all i c

end
end YMCS.Ward.Link
