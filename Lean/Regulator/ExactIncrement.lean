import ActualDefect
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]


abbrev ec (Y : Laws M) := fun U => (Y.e U:ℂ)
abbrev pc (Y : Laws M) := fun U => (Y.p U:ℂ)

theorem from_regular {Y : Laws M} (h : Y.good) (V : Field M) :
    logGap (Y.a V) (ec Y V) (pc Y V) = Y.loss V := Laws.real_log_eq h V

namespace Identifies
variable {D : Window l M} {Y : Laws (fine l M)}

theorem increment (j : Identifies D W t r) (p : 0 < t) (d : 0 < r)
    (hs : 0 ≤ heat τ t) (h : Y.Regular) (y : Y.good) (v : Y.live U)
    (x : relative ν W t r Y.a ≠ 0) (e : relative ν W t r (ec Y) ≠ 0)
    (z : relative ν W t r (pc Y) ≠ 0) :
    (Y.out D.cut hs).live V ∧
    (Y.out D.cut hs).loss V - Y.loss U =
      logGap (relative ν W t r Y.a) (relative ν W t r (ec Y))
        (relative ν W t r (pc Y)) := by
  have g := Laws.holds y D.cut hs
  have c := common_pos W ν p d
  have ca : (Y.out D.cut hs).a V =
      (common ν W t r : ℂ)*Y.a U*relative ν W t r Y.a := j.absolute W ν p d h.a v.1
  have ce : ec (Y.out D.cut hs) V =
      (common ν W t r : ℂ)*ec Y U*relative ν W t r (ec Y) :=
    j.positive_channel W ν p d h.e v.2.1.ne'
  have cp : pc (Y.out D.cut hs) V =
      (common ν W t r : ℂ)*pc Y U*relative ν W t r (pc Y) :=
    j.positive_channel W ν p d h.p v.2.2.ne'
  refine ⟨Laws.alive g (by rw [ca]; exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr c.ne') v.1) x),?_⟩
  rw [← from_regular g,← from_regular y,ca,ce,cp]
  exact strip_scalar c v.1 (Complex.ofReal_ne_zero.mpr v.2.1.ne')
    (Complex.ofReal_ne_zero.mpr v.2.2.ne') x e z

end Identifies

end
end YMCS.Torus.Vacuum.Comparison
