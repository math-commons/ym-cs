import LoopStepCanonicalPath
/-!
# Exact same-grid transfer of log convergence to every eligible history
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving

variable {l : ℕ+} {M : Shape} {β τ t c ε δ b η γ D : ℝ}
    {A A' P P' : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {B' : Branch l M β τ A'}
    {E : Branch l M β τ P} {E' : Branch l M β τ P'}
    {J J' : Laws (fine l M)} {W W' : Comparison.Window l M}
    {u : AngleSlot M → ℝ} {hs : 0 ≤ heat τ ε}

open YMCS.SignedCover.TiltDisk

variable {k : ℤ} {p : Axial.Setup l τ k} {X Y : Laws M}

theorem values (q : Same p.t p.c X Y) (u : AngleBox M p.c) :
    X.a (expPoint p.t u.val) = Y.a (expPoint p.t u.val) := by
  refine q _ ⟨_,⟨u.val,by simpa using u.property,rfl⟩,1,?_⟩ .signed
  funext e
  simp [rotate]

theorem anchors (q : Same p.t p.c X Y) : RegularCover.Anchor p X = RegularCover.Anchor p Y := by
  have z := values q (RegularCover.origin p M)
  change X.a (expPoint p.t 0) = Y.a (expPoint p.t 0) at z
  rw [Continuation.exp_zero] at z
  funext P
  simp only [RegularCover.Anchor,values q,z]

theorem same_log (q : Same p.t p.c X Y) : anchoredLog p X = anchoredLog p Y := by
  have e := anchors q
  unfold anchoredLog
  rw [e]

variable {H : ℕ} {R : ℝ}

/-- The per-site log cost can be chosen arbitrarily small on the actual
history, without passing to a cover or paying a periodic error. -/
theorem exact_cost (ht : 0 < τ) (g : Tracing p γ D R H) (s : SignedTest p γ D R H) :
    ∃ L : ℝ, ∀ B : ℝ, ∀ M : Shape, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
      ∀ F, L ≤ F → F ≤ B → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
        ∀ {X Y : Laws M}, ReadAt p γ D M F n X → ReadAt p γ D M F n' Y →
          ∀ u, ‖anchoredLog p Y u - anchoredLog p X u‖ ≤ ε := by
  obtain ⟨L,h⟩ := g.cap s
  refine ⟨L,?_⟩
  intro B M ε e
  have i := Forest.count_pos M
  obtain ⟨d,r⟩ := h B M (ε/Forest.count M) (div_pos e i)
  refine ⟨d,?_⟩
  intro F f w n j t v X Y x y u
  obtain ⟨J,K,a,b,q⟩ := r F f w n j t v
  rw [same_log (same ht y b),same_log (same ht x a)]
  have h := q u
  rw [perLog,perLog,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg i.le] at h
  exact (div_le_div_iff_of_pos_right i).mp h

end Canonical

end Step

#print axioms Step.Canonical.values
#print axioms Step.Canonical.anchors
#print axioms Step.Canonical.same_log
#print axioms Step.Canonical.exact_cost

end YMCS.Torus.WilsonLoop.Time
