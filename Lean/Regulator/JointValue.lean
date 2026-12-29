import AllAnchors
import StationaryTrace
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


open Conversion
variable (A₀ : Frame.Chart) {κ z s₀ d₀ : ℝ} (ht : 0 < t) (lt : t ≤ ρ)
  (a : 0 < η) (o : Window l r D D₀ R η)
  (j₀ : 0 ≤ J₀) (er : J₀*t ≤ 1)

variable (T : Fields M) (U₀ : Fields (fine l M))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U₀)
  (ds : Disk t J₀)
  (X : Displacement l M) (V : SeriesMat l M)
  (noise : Budget A₀ l r D R E J₀ Λ q t η z)
  (rawBound : Rows loc (rawMark l M) hr (sizeAt l r D R E t) Y)
  (matrix : KernelRows.Rows (geo l M hr) V (rootRate l r Λ q))
  (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))

variable {A₀ T X V h B}
  (g : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V)
  (hu : Box u) (hx : Box x)
  (hw : Box (enter t u))
  (point : ∀ j, evaluate (unitPoint (enter t u) hw) (rawSeries B t η X j) =
               (selected B (atField t (enter t u)) j.1 j.2:ℂ))
  (O : Op l M)
  (ev : Jacobian.read (unitPoint (enter t u) hw) V = mat O)

variable (k₁ : ℤ) {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  (X₀ : Displacement l M)

variable {s₁} (A₁ : Setup l r s₁)
  (room : Room A₁ D R E Λ q t z)
  (L₁ : Site (fine l M) → Series (Letter l M))

variable {P U U₀} {S : AnalyticHistory.Map (fine l M) M}
  {Z : SeriesMat l M}
  (dis : Displaced A₀ B H P U X T U₀ S Z V h D R K E J₀ ρ t η m Λ q z)
  (bound : RelativeBound s₁ k₁ L₁)
  (value : RelativeRows (η := η) (X := X) B t z k₁ V L₁)

def evaluateSource (F : TwoFields.Source l M (AngleSlot M)) (b : ℝ)
    (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Box u) (hx : Box x) :=
  let v := unitPoint u hu
  TwoFields.exponentAt F b (TwoFields.combined x (Conversion.coord v))
    (TwoFields.joint_unit hx (fun _ => v.le _))

lemma joint_equality :
    TwoFields.point x (Conversion.coord (unitPoint u hu)) hx (fun _ => (unitPoint u hu).le _) =
      unitPoint _ (both u x hu hx) := by
  unfold TwoFields.point
  unfold unitPoint
  congr 1
  funext i
  rcases i with i|i
  · rfl
  change Conversion.coord _ i = _
  rw [Conversion.coord,Occurrence.point]
  rfl

lemma evaluate_package (J : Site M → Series (Letter l M))
    (F₁ : Free l M → Series (Letter l M)) (b : ℝ) :
    evaluateSource (packageRows J L₁ F₁) b u x hu hx =
      (((b^2:ℝ):ℂ))⁻¹ * mixedValue J x u + (mixedValue L₁ x u + mixedValue F₁ x u) := by
  have k := joint_equality u x hu hx
  unfold TwoFields.point at k
  simp only [evaluateSource,TwoFields.exponentAt,k,Fintype.sum_sum_type,packageRows,
    Sum.elim_inl,Sum.elim_inr,surplus,Pi.zero_apply,map_zero,sum_const_zero,zero_add,
    pow_zero,Complex.ofReal_one,inv_one,one_mul,mixedValue,eval_eq _ _ (both u x hu hx),
    ← mul_sum]

def physicalFactor (F : Space2 l M → ℝ) (k : ℤ) (U : Field (fine l M)) (b z : ℝ)
    (O : Op l M) (x : Slot l M → ℝ) :=
  let y := injection O z x
  Complex.exp ((((b^2:ℝ):ℂ))⁻¹ * ((-(F y - F 0 - freeTerm z x):ℝ):ℂ)) *
    (determinant k (displace l M U y.ofLp) / determinant k U * (haarSin y:ℂ))

def RepresentsFactor (B : Branch l M β τ A) (t z : ℝ) (k : ℤ)
    (V : SeriesMat l M) (F₁ : TwoFields.Source l M (AngleSlot M)) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∃ hw : Box (enter t u),
    ∃ W : Form (leftAction B (atField t (enter t u))),
    Jacobian.read (unitPoint _ hw) V = mat (HighForm.root W.symm) ∧
    ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ), ∀ hx : Box x, ∀ b,
      Complex.exp (evaluateSource F₁ b u x hu hx) =
        let a := atField t (enter t u)
        physicalFactor (leftAction B a) k (B.center (lift a)) b z (HighForm.root W.symm) x
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
