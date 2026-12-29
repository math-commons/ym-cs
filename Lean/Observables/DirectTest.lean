import DirectInterval

/-!
# Local tests along actual minimizing branches suffice at all orders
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
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}
variable {r : Coefficients (subGrid l N i)}

open YMCS.ClassicalLift
variable {Z : Series (AngleSlot N)}

variable {J : Visits l N} {U : Actions l N} {Y : Field (subGrid l N d) → ℝ}
variable {T : Field N → Field (subGrid l N d)} {β : ℝ}


def DirectTests (p : Setup l τ k) :=
  ∃ q H G a : ℝ, Allow p q H G ∧ 0 < a ∧
    ∀ᶠ d : ℕ in atTop, ∀ {N : Shape} {Y : Field (subGrid l N d) → ℝ}
      {β : ℝ} {T : Field N → Field (subGrid l N d)},
      Arc p Y β T d → a*l.val^d ≤ β → ∃ (J : Visits l N) (U : Actions l N) (B : Moves l N),
        ScheduleAt p Y β T d J U ∧ Gauges p U B q d ∧ SequenceRows p B d H

theorem DirectTests.rows (v : DirectTests p) (s : SingleChart p.t) (t : Narrow l p.t) :
    RowTests p := by
  obtain ⟨q,H,G,a,e,g,z⟩ := v
  have f := mul_pos (Real.exp_pos (increase p H * (1-(1/2:ℝ))⁻¹)) (unitFee_pos p)
  have y : 0 < finalBound p H := f.trans_le
    (le_add_of_nonneg_right (mul_nonneg (fee_nonneg p) (sq_nonneg _)))
  refine ⟨_,a,y,g,?_⟩
  filter_upwards [z,eventually_gt_atTop 0] with d m h N Y β T path b
  obtain ⟨J,U,B,w,r,v⟩ := m path b
  obtain ⟨V,u,k⟩ := w.lift s r e.qpos e.strict
  obtain ⟨X,c⟩ := k.read
  have f := v.interval s t (path.gate h) e k c le_rfl
  exact ⟨V d,X d,u,f.smooth s t (c d le_rfl)⟩

theorem direct_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (DirectTests p → DirectTests q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨L,t⟩ := row_construction ht
  refine ⟨L,?_⟩
  intro l m x y a b e f s k P Q c d
  obtain ⟨p,q,⟨r₁,h₁,g₁⟩,⟨r₂,h₂,g₂⟩,w⟩ := t l m x y a b e f s k _ _
    (NearZero.both c (NearZero.both chart_choice (narrow_choice l)))
    (NearZero.both d (NearZero.both chart_choice (narrow_choice m)))
  exact ⟨p,q,r₁,r₂,fun u z => w (u.rows h₁ g₁) (z.rows h₂ g₂)⟩

#print axioms DirectTests.rows
#print axioms direct_construction

end YMCS.Marked.XJ.Match.Compatible.LocalLift
