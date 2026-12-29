import FrameDisk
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

open Smoothing.MatrixData
variable {P₀ : Potential l M} {S₀ : EdgeRows l M} {c a R₀ L₀ : ℝ}

def SmoothDisk (l : ℕ+) (τ R₀ c : ℝ) (h : 0 < r) (K y q δ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
    {A P : Field (fine l M) → ℝ} {Q : Field M → ℝ} {B : Branch l M β τ A}
    {E : Branch l M β τ P} {m H r₀ D : ℝ}, Solved τ (fine l M) β C A →
    Proxy h.le K y β A P → AtCore B P Q E q m H r₀ D →
    (∃ P₀ S₀, Representative B P₀ S₀ R₀ c) →
    ∀ {a : ℝ}, 0 < a → a ≤ δ → ∀ {v : Space M}, ‖v‖ ≤ a →
      Small q (lift v) ∧ Small q (E.center (lift v)) ∧ Contract l M a (E.center (lift v))

theorem proxy_frame (hl : 2 ≤ l.val) (ht : 0 < τ) (h : 0 < r)
    (k : 0 ≤ K) (w : 0 < y) (qt : 0 < q) (o₁ : 0 ≤ R₀)
    (s : 0 ≤ c) (d : c ≤ 1/8) :
    ∃ δ : ℝ, 0 < δ ∧ SmoothDisk l τ R₀ c h K y q δ := by
  obtain ⟨α,t,e,p,_,sol⟩ := proxy_solvers l ht
  let j := min r α
  have g : 0 < j := lt_min h e
  obtain ⟨ρ,o,_,le⟩ := ScoreRows.sizes l
  obtain ⟨b,f,bw,T,c⟩ := cap_recipe o w
  let D := mismatchPrice l (j+j) ρ
  have nn : 0 ≤ D := by unfold D mismatchPrice; positivity
  have price := fee_pos l g ht k nn
  obtain ⟨v,pv,solve⟩ := sol _ g (min_le_right _ _) _ _ f price
  have z₀ : 0 < v*(b/4) := by positivity
  obtain ⟨δ,g₀,res⟩ := frame_disk l o₁ s d qt z₀ p g.le
  obtain ⟨u,i,rw₀⟩ := proxy_size hl ht h k w qt qt
  obtain ⟨m₀,i₀,in₀⟩ := to_link qt
  obtain ⟨m₁,i₁,in₁⟩ := to_link i
  refine ⟨min δ (min (m₀/2) (m₁/2)),by positivity,?_⟩
  intro M β C A P Q B E m H r₀ D₀ old pr core rep a j₁ lim V V₀
  simp only [le_min_iff] at lim
  refine ⟨in₀ (by linarith),rw₀ old pr core _ (in₁ (by linarith)),?_⟩
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  obtain ⟨F,z,cost⟩ := assembly c o le g ht k hb hl w f bw
    (paid_slower (min_le_left _ _) pr.disk)
  obtain ⟨X,cx⟩ := solve old B pr.germ F z.value cost v pv le_rfl
  obtain ⟨m',s',h',_⟩ := data old
  exact res core rep (stationary_branch B s' m' ht h').1 pr.germ cx j₁ lim.1 V₀

end
end YMCS.Torus.Vacuum.Slice.Continuation
