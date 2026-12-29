import TripleRule
import DepthComponent

/-! Strengthening of TripleRule from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}
variable {G : Dens (fine l M)} {F : Dens M}
    {H₀ H₂ : YMCS.AnalyticHistory.Family M} {G₀ G₁ G₂ : JointSource l M}
    (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (upper : 0 < Λ)
    (cut : T₁.δ = cuts n) (limit : T₁.δ ≤ y)
    (temp : T₁.t = (Real.sqrt (β/l.val))⁻¹)
    (ready : TwoFields.Coarse.Ready s₂ (C₁ + T₀) T₁)

variable (h₀ : 2 ≤ l.val) (p : 0 ≤ T₀)
  (old : Solved τ (fine l M) β C A)
  (prev : Route l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n (fine l M) β C A G)
  (after : Route l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t (n+1)
    M (β/l.val) (Schur.step l M τ C) B.output F)
  (rep : ReadsCenter B t Y)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)
  (feed : Feeds s₁ s₂ B S t R K V L)
  (hess : HessianGerm B t Λ H₀) (eq : s₂.r = s₁.r)
  (cost : ∀ i, fixed s₁ (leftLevel k i) (rightLevel k i) R K ≤ C₁)
  (pay : ∀ i, ∃ Y, Payment B t (leftLevel k i) (rightLevel k i) Y ∧
    Eligible s₂.disk.data.pos t L₀ (H₀ + Y))

include geo ht upper cut limit temp ready h₀ p old prev after rep spec pos feed hess eq cost pay in
theorem trial_rule :
    ∃ g : LawIndex → Change l M,
      (∀ i, Supplies s₂.disk.data.pos (t/2) T₀ L₀ S (g i)) ∧
      SmallStep s₂.disk.data.pos t T₀ (TwoFields.Coarse.highPrice l T₁.u * T₁.t^2) S g ∧
      Axial.Rate l s₂.disk.data.pos t L₀ T₀ (C₁+T₀) T₁.δ T₁.u β (β/l.val) S g ∧
      Together s₁ s₂ R K t b d₀ τ cuts k n L₀ T₀
        (v := ⟨fine l M,β,C,A,G⟩) (w := ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩)
        S g (commonUnit l M τ Λ T₁) ∧
      TrialStep s₁ s₂ R K t τ L₀ T₀ T₁.δ (TwoFields.Coarse.highPrice l T₁.u) k n
        (v := ⟨fine l M,β,C,A,G⟩) (w := ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩) S g := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨s,L,w,m,H,W,q,d,c,z,e,f⟩ := geo.cores
  obtain ⟨E,y⟩ := fixed_center (B := B) c prev after
  have a := T₁.tp.trans_le T₁.td
  have cap := (limit.trans_lt geo.cap).le.trans (mul_le_mul_of_nonneg_right
    geo.width (positive_high s₂).le)
  obtain ⟨W₀,o₀⟩ := make_move T₁.tp c.lower c.upper geo.gate z e
    (geo.pos.trans_le geo.width) cap (f _ a limit) y (c.disk prev).germ rep spec pos feed
  have u (i : LawIndex) : ∃ g, Supplies s₂.disk.data.pos (t/2) T₀ L₀ S g ∧
      (∃ Y, Payment B t (leftLevel k i) (rightLevel k i) Y ∧
        HighPart s₂.disk.data.pos t T₀ (TwoFields.Coarse.highPrice l T₁.u * T₁.t^2)
          (H₀ + Y) g ∧
        Axial.Check s₂ B V S T₁ (C₁+T₀) t L₀ T₀ (leftLevel k i) (rightLevel k i) (H₀ + Y) g) ∧
      Acts s₂ B t d₀ L₀ T₀ Λ S W₀ T₁ k i g ∧
      TrialData s₁ s₂ R K t L₀ T₀ k i B S T₁ g := by
    obtain ⟨_,j,t⟩ := pay i
    obtain ⟨g,w,u,j₀,v⟩ := component_trial geo ht upper limit temp ready old y z e rep (c.disk prev).germ
      spec pos feed o₀ h₀ p eq hess j t (cost i)
    exact ⟨g,w,⟨_,j,u,j₀⟩,v⟩
  choose g v using u
  obtain ⟨_,yes,_⟩ := feed.2 0
  have ac := access geo.gate.pos ht old yes feed.1
  refine ⟨g,fun i => (v i).1,small_step (B := B) (H₀ := H₀) ac geo.gate.pos k ?_,
    Axial.rate geo.gate.pos old ac feed.1 yes eq (k := k) (H₀ := H₀) ?_ temp ready,
    triple_advance ht upper cut temp old o₀ (fun i => (v i).2.2.1),
    TrialStep.actual B T₁ (Inputs.reached h s₁.disk.data.pos prev) (Route.ends _ _ after).1
      rfl temp rfl (fun i => (v i).2.2.2)⟩
  · intro i
    obtain ⟨Y,j,r,_⟩ := (v i).2.1
    exact ⟨Y,j,r⟩
  · intro i
    obtain ⟨Y,j,_,r⟩ := (v i).2.1
    exact ⟨Y,j,r⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
