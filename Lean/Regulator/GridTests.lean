import HaarBudget
import PhysicalReturn
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {f : Test M}
    {U D : ℝ} {p : Budget} {B : ℝ}

/-- The input per test consists of a centered local estimate and a
positive moment. The two probabilities refer to the unrestricted law. -/
structure Checks (W : Laws N) (X Y : Laws M) (f : Test M) (U D : ℝ) where
  y : Field M → ℝ
  A : ℝ
  θ : ℝ
  T : ℝ
  shape : LocalTilt Y f A θ y
  moment : Tilt W Y T y
  prob : f.rare W X D
  lo : 0 ≤ θ
  hi : θ ≤ 1/2
  price : A + θ*T ≤ U

namespace Checks

theorem gain (c : Checks W X Y f U D) (h : W.good) (w : W.positive)
    (r : Run W X Y) (d : 0 ≤ D) :
    f.variation Y / W.scale Y ≤ exp (U-D/2) :=
  Calibration.bound (c.shape.event w (r.pairs h).1 c.moment
    (f.dominate w (r.pairs h).2 c.prob) c.lo c.hi c.price le_rfl) d

theorem pay (c : Checks W X Y f (p.K + p.L*p.v*B) (p.d*B)) (h : W.good)
    (w : W.positive) (r : Run W X Y) (b : 0 < B) :
    f.variation Y ≤ W.scale Y * exp (p.cap B) := by
  rw [mul_comm,← div_le_iff₀ (Laws.scale_pos w Y)]
  exact (c.gain h w r (mul_nonneg p.tail b.le)).trans (exp_le_exp.mpr (p.tail_le b.le))

/-- No test of the bare phase and no exponential moment at the starting grid. -/
def bare {β : ℝ} {k : ℤ} (h : 0 ≤ U)
    (a : f.rare (Laws.start M β k) (Laws.start M β k) D) :
    Checks (Laws.start M β k) (Laws.start M β k) (Laws.start M β k) f U D where
  y _ := 0
  A := 0
  θ := 0
  T := 0
  shape V _ n := by
    simp [Laws.zero_loss β k (Laws.alive (Laws.initial M β k) n),
      Laws.zero_loss β k (Laws.nonzero M β k)]
  moment := by
    let X := Laws.start M β k
    have b := (Test.sure M).mean_rare ((Test.sure M).probability (W := X) .start
      (Laws.initial _ _ _) (Laws.actual_positive _ _ _))
    simp only [Test.sure,mul_one,neg_zero] at b
    exact ⟨by simpa using X.mixture_integrable X, by simpa using b⟩
  prob := a
  lo := le_rfl
  hi := by norm_num
  price := by simpa using h

end Checks

end
end YMCS.Torus.Vacuum.Comparison
