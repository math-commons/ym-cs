import AxialStep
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

variable {E' : Branch l M β τ (candidate n t β A G)} {m₀ H₁' D₃ r₀ : ℝ}
  (old : Solved τ (fine l M) β C A)
  (core : AtCore B (candidate n t β A G) Q E' q m₀ H₁' r₀ D₃)
  (cover : Covers t q d) (margin : b < d)
  (rep : ReadsCenter B t Y) (pr : candidate n t β A G =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)
  (feed : Feeds s₁ s₂ B S t R K V L)
  (move₀ : Move s₁ s₂ R K t b T₁.t T₁.δ B E' W₀)
variable (h₀ : 2 ≤ l.val) (p : 0 ≤ T₀) (eq : s₂.r = s₁.r)
  (hess : HessianGerm B t Λ H₀)
  {i : LawIndex}
  (jump₀ : Payment B t (leftLevel k i) (rightLevel k i) H₂)
  (price : Eligible s₂.disk.data.pos t L₀ (H₀+H₂))
  (le : fixed s₁ (leftLevel k i) (rightLevel k i) R K ≤ C₁)

abbrev Change (l : ℕ+) (M : Shape) :=
  YMCS.AnalyticHistory.Family (fine l M) → Addition M

def Acts (s : Scale l m₁ H₁) (B : Branch l M β τ A) (t d₀ L₀ T₀ Λ : ℝ)
    (S : YMCS.AnalyticHistory.Map (fine l M) M)
    (W : Comparison.Window l M) (T : Parameters) (k : ℤ) (i : LawIndex) (g : Change l M) :=
  ∀ x x', YMCS.AnalyticHistory.fits s.disk.data.pos x T₀ →
    Accounts s.disk.data.pos (t/2) L₀ S x (g x) x' →
    ∀ {c J}, Slice.Admitted J → PatchLive J t d₀ → c ≠ 0 →
      GermPair A J (leftLevel k i) (rightLevel k i) c t x →
      let F := W.cut.applyK (heat τ T.t) J
      PatchLive F t d₀ ∧ GermPair B.output F (leftLevel k i) (rightLevel k i)
        (advance (commonUnit l M τ Λ T) c (increment S g x)) t x'

include geo ht upper limit temp ready old core cover margin rep pr spec pos feed move₀
    h₀ p eq hess jump₀ price le in
theorem one_component [LinearOrder (Free l M)] :
    ∃ g, Supplies s₂.disk.data.pos (t/2) T₀ L₀ S g ∧
      HighPart s₂.disk.data.pos t T₀ (TwoFields.Coarse.highPrice l T₁.u * T₁.t^2)
        (H₀+H₂) g ∧
      Axial.Check s₂ B V S T₁ (C₁+T₀) t L₀ T₀ (leftLevel k i) (rightLevel k i) (H₀+H₂) g ∧
      Acts s₂ B t d₀ L₀ T₀ Λ S W₀ T₁ k i g := by
  obtain ⟨G₁,a,_⟩ := feed.2 (leftLevel k i)
  obtain ⟨G₂,b₁,_⟩ := feed.2 (rightLevel k i)
  obtain ⟨G₀,w,_⟩ := feed.2 0
  refine ⟨_,joint_supply geo.gate.pos ht old a b₁ w feed.1 h₀ eq p le ready price.1 price.2,
    high_part geo.gate.pos ht old a b₁ w feed.1 h₀ eq p le ready (H₀+H₂),
    Axial.check a b₁ w feed.1 eq p le ready (H₀+H₂) L₀,?_⟩
  intro x x' fit acc c J e input non income
  obtain ⟨q₀,o,u⟩ := geo.kernel
  obtain ⟨_,g⟩ := income.symmetric old e non
  have hb := (Schur.history (tower_properties (Slice.data old).2.1).1).1
  have r := joint_cost eq a b₁ w p fit
  have y : TwoFields.Anchors s₂ (TwoFields.corners l M) (C₁+T₀)
      (joined G₁ G₂ G₀ + TwoFields.inserted x L) :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  exact earns_pair geo.gate cover core rep pr spec pos o u (feed_preserves geo.gate rep pos feed) e
    (limit.trans_lt geo.cap) y ready move₀.returns geo.width margin hb (temperature_sq l hb temp)
    upper income (total_feed a g feed.1) (total_feed b₁ g feed.1) (total_feed w g feed.1)
    hess jump₀ (join_once _ _ _ _) input acc

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
