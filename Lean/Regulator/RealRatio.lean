import ProbeExpansion
import RealCancellation
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.Vertices YMCS.PhysicalScalar YMCS.PhysicalRows
variable {τ t : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {Y : Laws (fine l M)} {P Q : Parameters} {q K J : ℝ}

def moved (W : Form (Slice.bare l M τ A V U)) (t : ℝ) (X : Modes l M) :=
  displace l M U (offset W t X).ofLp

def adjust (W : Form (Slice.bare l M τ A V U)) (t : ℝ) (X : Modes l M) : ℂ :=
  (Real.exp ((distance l M U V - distance l M (moved W t X) V)/(τ*t^2)) : ℂ) *
    haarSin (offset W t X) * restoreGaussian X

lemma point_ratio {f : Field (fine l M) → ℂ} {v : ℂ} {X : Modes l M}
    (a : Complex.exp v = varying W f t X) :
    f (moved W t X) ≠ 0 ∧ v.re = Real.log ‖f (moved W t X)‖ - Real.log ‖f U‖ +
      Real.log ‖adjust W t X‖ := by
  have e : Complex.exp v = f (moved W t X) / f U * adjust W t X := by
    rw [a,varying,adjust,moved]
    simp only [mul_assoc]
  have d := mul_ne_zero_iff.mp (e ▸ Complex.exp_ne_zero v :
    f (moved W t X) / f U * adjust W t X ≠ 0)
  have r := div_ne_zero_iff.mp d.1
  refine ⟨r.1,?_⟩
  calc
    _ = Real.log ‖Complex.exp v‖ := by rw [Complex.norm_exp,Real.log_exp]
    _ = _ := by
      rw [e,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr d.1) (norm_ne_zero_iff.mpr d.2),
        norm_div,Real.log_div (norm_ne_zero_iff.mpr r.1) (norm_ne_zero_iff.mpr r.2)]

structure ThreeSources (Y : Laws (fine l M)) (W : Form (Slice.bare l M τ A V U))
    (P : Parameters) (q : ℝ) [LinearOrder (Free l M)] where
  G : Modes l M → ℝ
  F : Modes l M → ℂ
  E : Modes l M → ℂ
  B : Modes l M → ℂ
  phys : SourceRows.Expansion (Free l M) Colour.Triple P G F q
  empty : SourceRows.Expansion (Free l M) Colour.Triple P G E q
  paired : SourceRows.Expansion (Free l M) Colour.Triple P G B q
  signed_value : ReadsOn W P G F Y.a
  empty_value : ReadsOn W P G E (ec Y)
  paired_value : ReadsOn W P G B (pc Y)

namespace ThreeSources
variable [LinearOrder (Free l M)] {W : Form (Slice.bare l M τ A V U)}
    (r : ThreeSources Y W P q)

theorem difference (y : Y.good) (X : Modes l M) (x : X ∈ Window.balls l M (P.δ/P.t)) :
    Y.live (moved W P.t X) ∧
    YMCS.PhysicalScalar.delta r.F r.E r.B X = Y.loss (moved W P.t X) - Y.loss U := by
  obtain ⟨j,a⟩ := point_ratio W (r.signed_value X x)
  have b := (point_ratio W (r.empty_value X x)).2
  have c := (point_ratio W (r.paired_value X x)).2
  refine ⟨Laws.alive y j,?_⟩
  rw [← Laws.real_log_eq y,← Laws.real_log_eq y]
  simp only [Complex.add_re,Complex.ofReal_re,ec,pc] at a b c
  unfold YMCS.PhysicalScalar.delta Laws.real_log
  linarith only [a,b,c]

end ThreeSources

end
end YMCS.Torus.Vacuum.Comparison
