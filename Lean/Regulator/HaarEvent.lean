import MassTests
import Calibration
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}


variable {N : Shape} {W : Laws N} {X Y : Laws M}
    {A θ T D L : ℝ} {y : Field M → ℝ} {f : Test M}

def LocalTilt (Y : Laws M) (f : Test M) (A θ : ℝ) (y : Field M → ℝ) :=
  ∀ V, f.w V ≠ 0 → Y.a V ≠ 0 → Y.loss V - Y.loss 1 ≤ A + θ*y V

structure Tilt (W : Laws N) (Y : Laws M) (T : ℝ) (y : Field M → ℝ) : Prop where
  integrable : Integrable (fun V => W.mixture Y V * Real.exp (y V)) (prior M)
  bound : (∫ V, W.mixture Y V * Real.exp (y V) ∂prior M) ≤ Real.exp T

namespace LocalTilt

theorem point (h : LocalTilt Y f A θ y) (w : W.positive) (g : Y.good)
    (V : Field M) :
    W.normalized Y V * f.w V ≤ W.mixture Y V * f.w V * Real.exp (A + θ*y V) := by
  by_cases p : f.w V = 0
  · simp [p]
  rw [mul_right_comm (W.mixture Y V)]
  exact mul_le_mul_of_nonneg_right (Laws.comparison w g (h V p)) (f.lo _)

theorem normalized (W : Laws N) (Y : Laws M) (f : Test M) :
    (∫ V, W.normalized Y V * f.w V ∂prior M) = f.variation Y / W.scale Y := by
  simp only [Laws.normalized,div_mul_eq_mul_div,integral_div,Test.variation]

def event (h : LocalTilt Y f A θ y) (w : W.positive) (g : Y.good)
    (t : Tilt W Y T y) (p : f.rare W Y D) (b : 0 ≤ θ) (u : θ ≤ 1/2)
    (r : A + θ*T ≤ L) {I : ℝ} (j : I ≤ f.variation Y) :
    Calibration.Event I (W.scale Y) L D where
  X := Field M
  ms := inferInstance
  μ := prior M
  p V := W.mixture Y V * f.w V
  h := W.mixture Y
  y := y
  W V := W.normalized Y V * f.w V
  t := θ
  A := A
  T := T
  tp := b
  ts := u
  price := r
  p0 V := mul_nonneg (Laws.mixture_nn w g V) (f.lo _)
  p1 V := mul_le_of_le_one_right (Laws.mixture_nn w g _) (f.hi _)
  dom := h.point w g
  iw := f.weight (Y.ia.norm.div_const _)
  ip := f.weight (W.mixture_integrable Y)
  ih := t.integrable
  prob := f.mean_rare p
  moment := t.bound
  test := by rw [normalized]; exact div_le_div_of_nonneg_right j (Laws.scale_pos w Y).le

/-- The positive event inputs can be checked on the two unrestricted
forward laws. No signed trace or signed probability occurs here. -/
theorem bound (h : LocalTilt Y f A θ y) (w : W.positive) (r : Run W X Y) (g : W.good)
    (t : Tilt W Y T y) (p : f.rare W X D) (b : 0 ≤ θ) (u : θ ≤ 1) :
    f.variation Y / W.scale Y ≤ Real.exp (A + θ*T - (1-θ)*D) := by
  have k := (r.pairs g).1
  rw [← normalized]
  exact AbsoluteMass.event (μ := prior M) (h := W.mixture Y)
    (p := fun V => W.mixture Y V * f.w V) b u
    (fun V => mul_nonneg (Laws.mixture_nn w k V) (f.lo _))
    (fun V => mul_le_of_le_one_right (Laws.mixture_nn w k _) (f.hi _))
    (h.point w k) (f.weight (Y.ia.norm.div_const _))
    (f.weight (W.mixture_integrable Y)) t.integrable
    (f.mean_rare (f.dominate w (r.pairs g).2 p)) t.bound

theorem absolute (h : LocalTilt Y f A θ y) (w : W.positive) (r : Run W X Y)
    (g : W.good) (t : Tilt W Y T y) (b : 0 ≤ θ) (u : θ ≤ 1/2) :
    f.variation Y / W.scale Y ≤ Real.exp (A + θ*T) := by
  simpa using Calibration.bound (h.event w (r.pairs g).1 t (f.probability r g w)
    b u le_rfl le_rfl) le_rfl

end LocalTilt

end
end YMCS.Torus.Vacuum.Comparison
