import LevelCenterAffine
/-!
# The capped modulus is bounded in terms of one vacuum evaluation
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}
variable {Y : Shape3 → ℕ → Record}

def vacuumSize (x : Record) := ‖x.law.a 1‖

theorem LogTest.vacuum {I : Laws (fine l M)} (z₀ : LogTest p₀ K₀ W I s t)
    (hs : 0 < s) (fund : p₀.Fits K₀ M s t v) (ht₀ : 0 ≤ t) :
    (capLaw s (I.out W.cut ht₀)).mass ≤
      ‖(I.out W.cut ht₀).a 1‖ * exp (p₀.C * Forest.count M) := by
  have dk : z₀.data.Disk W I s t v :=
    ⟨mul_nonneg p₀.coeff.le (sq_nonneg _),fund.small,z₀.disk,z₀.liftPhase,
      z₀.diff,z₀.val,z₀.size,fund.paid⟩
  have e := dk.envelope (C:=p₀.C) (b:=p₀.κ+2*p₀.c^2) (a₀:=p₀.d₀) hs.le z₀.output
  let F₀ := cappedOut W I s t
  have y₀ : F₀ 1 = ‖(I.out W.cut ht₀).a 1‖ := by
    unfold F₀
    rw [cappedOut,Set.indicator_of_mem (vacuum_in M hs.le)]; rfl
  let cost := F₀ 1 * exp (p₀.C * Forest.count M)
  have nn : 0 ≤ cost := by unfold cost; rw [y₀]; positivity
  have u (V : Field M) : F₀ V ≤ cost := by
    by_cases ne : F₀ V = 0
    · rwa [ne]
    refine (e.outer V ne).trans (mul_le_of_le_one_right nn ?_)
    rw [Torus.gauge,Real.exp_le_one_iff]
    have hp := p₀.coupling
    have t₁ := Torus.energy_nonneg V
    nlinarith only [mul_nonneg (mul_nonneg
      (show 0 ≤ p₀.κ+2*p₀.c^2 by positivity) ht₀) t₁]
  rw [signed_cap,← integral_indicator (borel M s),← y₀]
  have k₀ := integral_mono (output_integral W I ht₀ s) (integrable_const cost) u
  simpa [Measure.real,cost,cappedOut] using k₀

#print axioms LogTest.vacuum

end YMCS.Level.PureGuard
