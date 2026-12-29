import JointDensity
import ContinuousBranch
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


structure Allowance where
  K : ℝ
  y : ℝ
  q : ℝ
  cost : 0 ≤ K
  analytic : 0 < y
  real : 0 < q

structure Ready (τ : ℝ) (hr : 0 ≤ r) (w : Allowance)
    {N : Shape} (β : ℝ) (C : Schur.Cov N) (A : Field N → ℝ) : Prop where
  old : Solved τ N β C A
  disk : Paid hr w.K w.y β A
  real : Matches A w.q

lemma Ready.coupling {w : Allowance} (u : Ready τ hr w β C A) : 0 < β :=
  (Schur.history (tower_properties (data u.old).2.1).1).1

def Solvers (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (t : ℝ) :=
  ∀ b K : ℝ, 0 < b → 0 ≤ K → ∃ v : ℝ, 0 < v ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∀ F : Entries l M → Series (Letter l M),
    Models F b β τ A → AnchoredCost F hr K (placeAt l M) → Charts B hr (b/4) t v

theorem setup (l : ℕ+) (ht : 0 < τ) :
    ∃ (r t : ℝ) (h : 0 < r), 0 < t ∧ t ≤ 1/2 ∧ Solvers l τ h.le t := by
  obtain ⟨r,t,h,p,c,f⟩ := uniform_energy l ht
  refine ⟨r,t,h,p,c,?_⟩
  intro b K a k
  obtain ⟨v,o,g⟩ := f b K a k
  refine ⟨v,o,?_⟩
  intro M β C A old B F m z σ s e
  exact g old B s e F (placeAt l M) m z

theorem initial (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) :
    ∃ w, ∀ N : Shape, ∀ β, 0 < β →
      Ready τ hr w β (Schur.wilson N) (fun U => β * Torus.energy U) := by
  obtain ⟨ρ,p,e,_⟩ := ScoreRows.sizes l
  obtain ⟨b,a,T,g⟩ := ScoreRows.recipe p
  refine ⟨⟨3*facePrice r ρ,b,1,by unfold facePrice; positivity,a,one_pos⟩,?_⟩
  intro N β hb
  exact ⟨.start N hb,start hr g p e β hb N,
    fun V y _ _ => congrArg (β * ·) (energy_rotated y V)⟩

structure Layer (t : ℝ) where
  b : ℝ
  σ : ℝ
  d : ℝ
  cost : ℝ
  bound : ℝ
  next : Allowance
  input : 0 < b
  factor : 0 < σ
  le : σ ≤ 1
  interior : 0 < d
  charge : 0 ≤ cost
  room : next.q ≤ d
  radius : next.y ≤ σ*(b/4)*t

def Carries (hr : 0 ≤ r) (t : ℝ) (s : Layer t)
    (C : Schur.Cov (fine l M)) (B E : Branch l M β τ A) :=
  (∃ F : Entries l M → Series (Letter l M), JointBound hr s.bound s.b β τ A F ∧
    AnchoredCost F hr s.cost (placeAt l M)) ∧
  (∃ X, LocalChoice B E s.next.q s.d hr s.σ (s.b/4) t X) ∧
  Ready τ hr s.next (β/l.val) (Schur.step l M τ C) E.output

end
end YMCS.Torus.Vacuum.Slice.Continuation
