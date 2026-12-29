import FieldGerm
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.Ward Conversion
variable {m₁ H₁ : ℝ} {s₁ : Scale l m₁ H₁} {k₁ : ℤ} {z : ℝ}
  {S : AnalyticHistory.Map (fine l M) M} {V : SeriesMat l M}
  {G₁ : JointSource l M} {L₂ : JointLift l M}
  {B : Branch l M β τ A} (p₀ : 0 < t)
  (lifted : LiftGerm B t z V L₂) (ok : TestedRows s₁ B S V t z k₁ R K G₁ L₂)
  (D₂ : Domain (fine l M))
variable {D₃ : Domain M}
  (ht : 0 < τ)
variable {incoming : AnalyticHistory.Family (fine l M)}
  (inv : Invariant D₂ (t/2) incoming)
  (tied : AlignedCenters B S D₂ D₃ (t/2))
  (germ : RepresentsFeed B t z k₁ V S G₁ incoming)
variable (s₂ : Scale l m₁ H₁) (P₁ : YMCS.Vertices.Parameters)

include tied inv in
theorem local_ray {U : Field M} {g : Frames M}
    (u : U ∈ D₃.carrier) (v : rotate g U ∈ D₃.carrier)
    (a : ∀ h : Box (Link.angular (t/2) U),
      readsField B S G₁ incoming k₁ t z _ h U (B.center U))
    (b : ∀ h : Box (Link.angular (t/2) (rotate g U)),
      readsField B S G₁ incoming k₁ t z _ h (rotate g U) (B.center (rotate g U)))
    (hu : Box (Link.angular (t/2) U)) (hv : Box (Link.angular (t/2) (rotate g U)))
    (X₁ : Modes l M) :
    ∀ᶠ c : ℝ in 𝓝 0,
      let x := rayHigh s₂ P₁ X₁ c
      let y := rayHigh s₂ P₁ (TwoFields.turn (Slice.high l M g) X₁) c
      ∀ hx : Box x, ∀ hy : Box y,
        Complex.exp (evaluateSource G₁ P₁.t _ x hu hx) =
        Complex.exp (evaluateSource G₁ P₁.t _ y hv hy) := by
  have e : Related D₃ (t/2) (Link.angular (t/2) (rotate g U)) (Link.angular (t/2) U) :=
    ⟨hv,hu,g,U,u,v,rfl,rfl⟩
  have d := equal_old _ inv tied e
  obtain ⟨r,hc⟩ := tied.2.2 U g u v
  have k := tied.2.1 _ v
  rw [r] at b k
  obtain ⟨W₁,t₁⟩ := a hu
  obtain ⟨W₂,t₂⟩ := b hv
  have y := value_rotation s₂ P₁ X₁ W₁ W₂ hc inv (tied.2.1 U u) k (k₁ := k₁) (z := z)
  filter_upwards [y,(direction_limit s₂ P₁ X₁).eventually t₁,
    (direction_limit s₂ P₁ (TwoFields.turn (Slice.high l M g) X₁)).eventually t₂]
    with c eq c₁ c₂ _ _ hx hy
  have i := c₁ hx P₁.t
  have j := c₂ hy P₁.t
  rw [Complex.exp_add] at i
  rw [Complex.exp_add,d] at j
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (i.trans (eq.symm.trans j.symm))

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
