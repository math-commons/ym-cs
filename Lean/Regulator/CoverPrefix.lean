import MassAnchor
import DeckSchedule
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
variable {Q : ℕ → (ℕ → Level) → Prop} {x : ℕ → ℝ} {m : ℕ+}
  {j i N : ℕ} {γ B C E K μ : ℝ}
def Setup.dataAt (p : Setup l τ k) (γ K : ℝ) :=
  PrefixBounds p.s₁ p.s₂ τ p.t p.b p.c p.R p.K p.ε γ K p.T k

/-- Every point is on the original measured schedule. The control on
the analytic inputs can extend beyond the prefix under consideration. -/
def Traced (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (M : Shape) (B : ℝ) (i : ℕ) (x : ℕ → ℝ) :=
  ∃ (n : ℕ) (z : ℕ → Level) (u : Ledger z) (v : Level) (I J : Laws v.grid) (T : Profile v.grid),
    i ≤ n ∧ v.grid = M ∧ v.coupling = B ∧ x = u.offset ∧
    Q n z ∧ u.Balanced p.s₂ p.t p.L p.T n ∧
    Nonempty (Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k i v I J T)

def Observed (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (M : Shape) (B : ℝ) (i : ℕ) (r : ℝ) :=
  ∃ x, Traced p Q M B i x ∧ r = x i

lemma PathLog.end_point (h : PathLog p Q M B n x) :
    Traced p Q M B n x := by
  obtain ⟨z,u,I,J,T,e,f,rfl,p₀,b,w⟩ := h
  exact ⟨n,z,u,z n,I,J,T,le_rfl,e,f,rfl,p₀,b,w⟩

lemma Traced.before (h : Traced p Q M B (i+1) x) :
    Traced p Q (fine l M) (B*l.val) i x := by
  obtain ⟨n,z,u,v,I,J,T,a,e,f,rfl,q,b,⟨w⟩⟩ := h
  cases w with
  | @next _ M' β C A G F L I J T E W ε hist _ _ _ _ _ _ =>
    refine ⟨n,z,u,⟨fine l M',β,C,A,G⟩,I,J,T,by omega,congrArg (fine l) e,?_,rfl,q,b,⟨hist⟩⟩
    rw [← f]
    exact (div_mul_cancel₀ β (by positivity : (l.val:ℝ) ≠ 0)).symm

lemma Traced.prefix (h : Traced p Q M B (n+j) x) :
    Traced p Q (inputGrid l j M) (B*l.val^j) n x := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,mul_one]
    exact h
  | succ j ih =>
    have y : Traced p Q M B ((n+1)+j) x := by rw [show (n+1)+j=n+(j+1) by omega]; exact h
    have e := (ih y).before
    rw [pow_succ,← mul_assoc,inputGrid,Function.iterate_succ_apply']
    exact e

theorem Observed.path {r : ℝ} (h : Observed p (p.dataAt γ K) M B n r) :
    ∃ (Y : Laws M) (A : Field M → ℝ),
      CutPath l τ p.t p.c p.b p.ε (rateOut p.s₂) γ K k n B A Y ∧
      Y.loss 1 = r := by
  obtain ⟨x,⟨n',z,u,v,I,J,T,a,e,f,rfl,q,b,⟨w⟩⟩,rfl⟩ := h
  subst M B
  exact ⟨J,v.action,path_of_prefix q b a w,
    read_loss b a p.room.live.le p.room.strict w.run⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
