import StepGauge

/-!
# A one-step bound and linear interval estimates suffice for the local fields
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

open YMCS.Torus.Prediction
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation
variable {v : AngleSlot M → ℝ} {A : ℝ → AngleSlot M → ℝ}

variable {Y : Field M → ℝ} {β : ℝ} {T : Field N → Field M}
variable {J : Visits l N} {U : Actions l N} {Y₁ : Field (subGrid l N d) → ℝ}
variable {T₁ : Field N → Field (subGrid l N d)}


def LinearTests (p : Setup l τ k) :=
  ∃ C q a : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ fee p q < 1 ∧ 0 < a ∧
    ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (subGrid l N d) → ℝ}
      {β : ℝ} {T : Field N → Field (subGrid l N d)},
      Arc p Y β T d → a*l.val^d ≤ β → ∃ (J : Visits l N) (U : Actions l N) (B : Moves l N),
        ScheduleAt p Y β T d J U ∧ Gauges p U B q d ∧ MatrixTests p (derivatives p B) C d

theorem LinearTests.propagation (h : LinearTests p) (s : SingleChart p.t) (g : Narrow l p.t) :
    PropagationTests p := by
  obtain ⟨C,q,a,c,b,v,x,t⟩ := h
  refine ⟨C*unitFee p,q,a,mul_nonneg c (unitFee_pos p).le,x,?_⟩
  filter_upwards [t] with d y N Y β T path e
  obtain ⟨J,U,B,w,u,m⟩ := y path e
  obtain ⟨V,r,z⟩ := w.lift s u b v
  exact ⟨V,B,r,z,m.targets s g z z.response⟩

theorem linear_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (LinearTests p → LinearTests q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := propagation_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,⟨r₁,h₁,g₁⟩,⟨r₂,h₂,g₂⟩,w⟩ := t l m x y a b e f s k _ _
    (NearZero.both c (NearZero.both chart_choice (narrow_choice l)))
    (NearZero.both d (NearZero.both chart_choice (narrow_choice m)))
  exact ⟨p,q,r₁,r₂,fun u z => w (u.propagation h₁ g₁) (z.propagation h₂ g₂)⟩

#print axioms LinearTests.propagation
#print axioms linear_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
