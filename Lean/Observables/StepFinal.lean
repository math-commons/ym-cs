import StepTargets

/-!
# A criterion on contractions and rows agreeing to first order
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


def PropagationTests (p : Setup l τ k) :=
  ∃ C q a : ℝ, 0 ≤ C ∧ 0 < a ∧
    ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (subGrid l N d) → ℝ}
      {β : ℝ} {T : Field N → Field (subGrid l N d)},
      Arc p Y β T d → a*l.val^d ≤ β → ∃ (V : Views l N) (B : Moves l N),
        InFrame p T (V d) ∧ Steps p V B q d ∧ Targets p B C d

theorem PropagationTests.loops (h : PropagationTests p) (s : SingleChart p.t) :
    LateLoopTests p := by
  obtain ⟨C,q,a,c,f,b⟩ := h
  refine ⟨stepCost p C,stepBound p C 1,fee p q,shapeFee p C,a,le_max_left ..,
    stepBound_nonneg p c 1,(stepBound_nonneg p c 2).trans (le_max_left ..),f,?_⟩
  filter_upwards [b] with d v N Y β T path u
  obtain ⟨V,B,e,x,t⟩ := v path u
  obtain ⟨X,k⟩ := t.loops x s
  exact ⟨X,V,e,k⟩

theorem propagation_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (PropagationTests p → PropagationTests q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := loop_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,⟨r₁,h₁⟩,⟨r₂,h₂⟩,w⟩ := t l m x y a b e f s k _ _
    (NearZero.both c chart_choice) (NearZero.both d chart_choice)
  exact ⟨p,q,r₁,r₂,fun u z => w (u.loops h₁) (z.loops h₂)⟩

#print axioms PropagationTests.loops
#print axioms propagation_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
