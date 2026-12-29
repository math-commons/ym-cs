import AxialView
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

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

variable {O : Op l M} {N₁ N₂ : YMCS.AnalyticHistory.Family (fine l M)}
  {D' : Domain (fine l M)} {Y₁ : Rows (fine l M)}

def tollAt (B : Branch l M β τ A) (O : Op l M) (z b : ℝ) (x : Slot l M → ℝ) : ℝ :=
  (b^2)⁻¹ * (-(face B (injection O z x) - face B 0 - freeTerm z x))

def jac (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) := (haarSin (injection O z x):ℂ)

def ratio (k : ℤ) (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) :=
  determinant k (shiftedField O z x) / determinant k (1 : Field (fine l M))

def commonTerm (B : Branch l M β τ A) (O : Op l M) (t z b : ℝ)
    (N : YMCS.AnalyticHistory.Family (fine l M)) (x : Slot l M → ℝ) :=
  Complex.exp (tollAt B O z b x) * jac O z x * Complex.exp (sumAt N (angle O t z x))

lemma read_one (v : frameAt B t V O) (f : RepresentsFeed B t z k V S R₁ N₁)
    (p : ReadsPoint S 0 0) (h : ∀ i, Scalar.value (N₁ i) 0 = 0) :
    ∀ᶠ x in 𝓝 0, ∀ b, response R₁ b 0 x =
      commonTerm B O t z b N₁ x * ratio k O z x := by
  obtain ⟨hw,W,g,r⟩ := f.self_of_nhds zero_box
  have eq : injection (HighForm.root W.symm) z = injection O z :=
    funext fun x => (high_agrees (z := z) (x := x) hw _ g).symm.trans (v.2 z x)
  filter_upwards [r,Propagation.boxes] with x hx y b
  have a := hx y b
  dsimp only at a
  rw [at_origin p h,zero_add,← response_eq] at a
  rw [a]
  simp only [physicalFactor,angleAt,eq,(fixed B t).2,(fixed B t).1,center_one,commonTerm,
    ratio,tollAt,angle,shiftedField,jac,Complex.ofReal_mul,Complex.ofReal_inv]
  ring

lemma ratio_zero (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) : ratio 0 O z x = 1 := by
  simp [ratio,det_zero]

def Represents (B : Branch l M β τ A) (O : Op l M) (t z : ℝ) (k j : ℤ)
    (N : YMCS.AnalyticHistory.Family (fine l M)) (F : JointSource l M) :=
  ∀ᶠ x in 𝓝 0, ∀ b, response F b 0 x =
    commonTerm B O t z b N x * (ratio k O z x * ratio j O z x)

theorem read_pair (v : frameAt B t V O) (f : RepresentsFeed B t z k V S R₁ N₁)
    (g : RepresentsFeed B t z j V S R₂ N₁) (a : RepresentsFeed B t z 0 V S R₃ N₁)
    (p : ReadsPoint S 0 0) (h : ∀ i, Scalar.value (N₁ i) 0 = 0) :
    Represents B O t z k j N₁ (joined R₁ R₂ R₃) := by
  filter_upwards [read_one v f p h,read_one v g p h,read_one v a p h,Propagation.boxes]
    with x e d u hx b
  have y := u b
  rw [ratio_zero,mul_one] at y
  have r : commonTerm B O t z b N₁ x ≠ 0 := y ▸ (show response R₃ b 0 x ≠ 0 from Complex.exp_ne_zero _)
  rw [response_exp b zero_box hx,e b,d b,y]
  field_simp

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
