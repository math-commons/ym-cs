import CoverCancel
import MassCriterion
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
variable {G H : Shape} {w T : ℝ}

lemma PeriodCost.three {d h : ℕ → ℝ}
    (s : PeriodCost p Q (m.val/T) (2*V) (B*l.val^j) K)
    (r : Along p Q) (f : p.B ≤ B*l.val^j)
    (sh : WindowSize a V (B*l.val^j) M) (t : Tall (2*(l.val^j*m.val)) M)
    (b : 0 < B) (u : B ≤ T)
    (obs : PathLog p Q M (B*l.val^j) n x)
    (cube : PathLog p Q (doubled m) B (n+j) d)
    (half : PathLog p Q (halved m) B (n+j) h) :
    |remainder (copies l m j M) (x n) (d n) (h n)| ≤ (1+22*copies l m j M)*K := by
  obtain ⟨m₀,g₀,h₀⟩ := input_window t b u sh
  have z : copies l m j M = count M / count (inputGrid l j (doubled m)) := by
    rw [copies,input_count]
  rw [z]
  exact s.common r f (input_cover l j m) (input_ratio l j m) (input_le t) sh.2
    m₀ g₀ h₀ ⟨x,obs.end_point,rfl⟩ ⟨d,cube.end_point.prefix,rfl⟩ ⟨h,half.end_point.prefix,rfl⟩

theorem ReadyAlong.uniform (s : ReadyAlong p Q m D C E K)
    (hl : 2 ≤ l.val) (cover : ScalarCover p Q) : UniformMass p := by
  refine ⟨p.rate D,?_⟩
  intro a V ha hv
  obtain ⟨pr,run,q⟩ := s
  obtain ⟨T,r⟩ := eventually_atTop.mp (q.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (2*(m.val:ℝ)/a))))
  obtain ⟨_,v,g⟩ := r T le_rfl
  have b := zero_lt_one.trans_le v
  obtain ⟨L,u,later⟩ := cover (m.val/(T*l.val)) (2*V) (by positivity) (by positivity)
  let W := V*(T*l.val)^3/count (doubled m)
  refine ⟨p.base + allowance m V (T*l.val) C E K + (1+22*W)*L,?_⟩
  filter_upwards [window_room p ha hv,small_tilt p,eventually_ge_atTop p.B,
    eventually_ge_atTop T,later] with F w t f j₀ z M shape n
  obtain ⟨x,y,ob,xq⟩ := stop_along run pr f t.2 (w M shape).1 (w M shape).2 n
  obtain ⟨j,B,q₀,h,e,t₀⟩ := scale_choice hl j₀ b ((div_le_iff₀' ha).mp g) ha shape
  subst F
  obtain ⟨⟨d,co,x₁⟩,⟨i,ho,x₂⟩,i₀⟩ := (r B q₀).1 (n+j)
  have p₀ := b.trans_le q₀
  have y₀ := (abs_le.mp (z.three run f shape t₀ p₀ h ob co ho)).2
  have y₁ : copies l m j M ≤ W := copies_bound l m p₀ hv h shape
  refine ⟨x n,y,xq.1,(mass_transfer p₀ h hv shape t₀ x₁ x₂ i₀ xq).trans
    (exp_le_exp.mpr ?_)⟩
  linarith only [y₀,mul_le_mul_of_nonneg_right y₁ u]

/-- The only extra predicate here compares single pairs of recorded
prefixes. The auxiliary cover can have arbitrarily large volume. -/
def PhysicalCovers (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (p : Setup l τ k) (m : ℕ+) (γ A C μ D U V K : ℝ),
    FoldBudget l k p.t p.c (rateOut p.s₂) γ A C μ ∧
    ReadyAlong p (p.dataAt γ A) m D U V K ∧
    (ScalarCover p (p.dataAt γ A) → UniformMass p)

theorem TestedCoupled.covers (h : TestedCoupled l τ k)
    (hl : 32 ≤ l.val) (ht : 0 < τ) : PhysicalCovers l τ k := by
  obtain ⟨p,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨m,D,U,V,K,q⟩ := ready.ready_along hl ht w
  exact ⟨p,m,γ,A,C,μ,D,U,V,K,w,q,q.uniform (by omega)⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
