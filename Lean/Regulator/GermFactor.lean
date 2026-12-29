import JointValue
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

variable (cen : ReadsCenter B t (rawSeries B t η X))

include dis room value cen in
theorem Displaced.factor :
    RepresentsFactor B t z k₁ V (sources A₀ B P U X T V t η z L₁) := by
  have d := dis.prepared
  have a := enter_limit M t
  filter_upwards [dis.physical,a.eventually cen,
    a.eventually ((small_field t).eventually (selected_point B))] with u f p y hu
  have v := enter_box d.front u hu (row_norm _ _ _ _ d.conversion)
  obtain ⟨W,_,_,ev,ph⟩ := f v
  refine ⟨v,W,ev,?_⟩
  filter_upwards [ph] with x e hx b
  have k := (value u x hu hx v (p v) _ ev).2.2
  rw [y] at k
  have j := d.haar_value u x hu hx v _ ev room.haar
  unfold sources
  rw [evaluate_package,Complex.exp_add,Complex.exp_add,k,j]
  unfold physicalFactor
  unfold mixedValue
  rw [e]

def motionMap (A₀ : Frame.Chart) (B : Branch l M β τ A) (L : Lift l M)
    (X : Displacement l M) (T : Fields M) (U₀ : Fields (fine l M))
    (V : SeriesMat l M) (t η z : ℝ) :=
  updated L X T U₀ (inserted A₀ T X V B η t z)

abbrev JointSource (l : ℕ+) (M : Shape) := TwoFields.Source l M (AngleSlot M)
abbrev JointLift (l : ℕ+) (M : Shape) := TwoFields.LiftRows l M (AngleSlot M)

structure TestedRows (s₁ : Scale l m₁ H₁) (B : Branch l M β τ A)
    (S : AnalyticHistory.Map (fine l M) M) (V : SeriesMat l M) (t z : ℝ)
    (k₁ : ℤ) (R K : ℝ) (G₁ : JointSource l M) (L₂ : JointLift l M) : Prop where
  cost : TwoFields.Anchors s₁ (TwoFields.corners l M) (fixedCost s₁ k₁ R K) G₁
  reads : RepresentsFactor B t z k₁ V G₁
  lift : TwoFields.accepts s₁ (TwoFields.corners l M) L₂
  old : ∀ v : InputValue M, TwoFields.agreesAtZero L₂ (Conversion.coord v) (fun _ => v.le _) S v

include dis room cen e lt in
theorem Displaced.rows (p : 1 ≤ R) :
    ∃ G₁, TestedRows s₁ B S V t z k₁ R K G₁
      (motionMap A₀ B P.angled X T U₀ V t η z) := by
  obtain ⟨L₁,b,c⟩ := dis.prepared.relative k₁ A₁ room
  obtain ⟨q,y⟩ := dis.accepts s₁ A₁.same
  exact ⟨_,dis.anchors H e lt k₁ A₁ room L₁ b p,dis.factor H k₁ A₁ room L₁ c cen,q,y⟩
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
