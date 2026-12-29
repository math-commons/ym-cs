import SourceIdentity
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

variable (U₁ : AnalyticHistory.Map (fine l M) M)

variable (Z : SeriesMat l M)
  (cap : Reference P L D h R D₀ δ)
  (ok : Ready (3*R) D₀ (max K (2*(3*R))) ρ)
  (sm : R*ρ ≤ δ/2) (hl : 2 ≤ l.val)
  (c₁ : Carries h K ρ t β A G)
  (X₀ : Displacement l M)
  (st : ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G)
    X X₀ h (3*R) D₀ K ρ)
  (lo : LocalData B (adjusted P L ρ) G t η)

def classicalCost (R K ρ t : ℝ) :=
  t^2 * (R + 3*R*ρ + (max K (2*(3*R))*ρ^3/4))

structure ClassicalSlice (B : Branch l M β τ A) (P : Background l M)
    (U : Joint l M) (h : 0 < r) (R K ρ t η : ℝ) (X : Displacement l M) : Prop where
  positive : 0 < β
  quad : ∀ j, cost (w loc h.le {Slice.corner l M j}) (P.quad j) ≤ R
  rest : jointPays h.le (3*R*ρ) P.rest
  inherited : jointPays (add_nonneg h.le h.le) (max K (2*(3*R))*ρ^3/4) U
  shift : Rows loc (rawMark l M) h.le (1/8) X
  trial : TrialIdentity B P U t η

include old cap ok sm hl c₁ st lo e in
theorem classical_slice :
    ClassicalSlice B (adjusted P L ρ) (inherited (adjusted P L ρ).angled G)
      h R K ρ t η X := by
  let Q := adjusted P L ρ
  have s := ok.positive
  have c := control h P L s e cap sm ok.room
  have p : pays h.le (max K (2*(3*R))*ρ^3) (tail G) := fun i =>
    (c₁.2 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have b := joint_step h Q c ok hl p
  rw [Propagation.twice] at b
  refine ⟨(Schur.history (tower_properties (data old).2.1).1).1,?_,c.remainder,b,
    (fun i => (st.1.shifted i).trans ok.room),
    trial_from_input B Q G old c₁.1 lo (adjusted_box h P L s e cap sm)⟩
  intro j
  have f := price_at s e (w loc h.le {Slice.corner l M j}) (P.quad j) 0
  rw [cap.quadratic,pow_zero,one_mul] at f
  exact f.trans (cap.quad j)

variable {A₀ T X V h B P U}
  (g : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V)
  (c₂ : ClassicalSlice B P U h R K ρ t η X)

include g c₂ dr in
theorem Prepared.classical_cost (j : Site M) :
    cost (weightAt (l := l) hs j)
      (source P U T X (inserted A₀ T X V B η t z) t j) ≤ classicalCost R K ρ t :=
  source_price h.le P U T X hs dr _ c₂.shift g.conversion (g.price_at hs dr)
    c₂.quad c₂.rest c₂.inherited j
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
