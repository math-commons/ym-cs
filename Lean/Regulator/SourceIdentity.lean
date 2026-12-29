import EnergySecond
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

variable (xf : Rows loc (rawMark l M) h.le (1/8) X)
  (hb : 0 < β) (tr : TrialIdentity B P U t η)

variable (center : ReadsCenter B t (rawSeries B t η X))
  {Z : SeriesMat l M} (rt : readsRoot B t m Λ Z V)

def PhysicalSource (B : Branch l M β τ A) (t m Λ z : ℝ) (Z V : SeriesMat l M)
    (J : Site M → Series (Letter l M)) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hw : Box (enter t u),
    ∃ W : Form (leftAction B (atField t (enter t u))),
    Controls m Λ W ∧ Jacobian.read (unitPoint _ hw) Z = mat W.op ∧
    Jacobian.read (unitPoint _ hw) V = mat (HighForm.root W.symm) ∧
    ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
      (∑ i, evaluateReal (J i) (Sum.elim x u)) =
        let f := leftAction B (atField t (enter t u))
        ((-(f (injection (HighForm.root W.symm) z x) - f 0 - freeTerm z x):ℝ):ℂ)

lemma source_total (N : Changes l M) (t : ℝ) (T : Fields M) (X : Displacement l M)
    (hu : Box u) (hx : Box x) :
    (∑ i, evaluateReal (source P U T X N t i) (Sum.elim x u)) =
      evaluateReal ((-(t^2)) • TwoFields.strip 2 (fullRow P U T X N)) (Sum.elim x u) := by
  simp only [fullRow,HighRay.strip_sum,smul_sum,eval_eq _ _ (both u x hu hx),map_sum,source]

include g xf hb tr center rt in
theorem Prepared.physical :
    PhysicalSource B t m Λ z Z V
      (source P U T X (inserted A₀ T X V B η t z) t) := by
  have a := enter_limit M t
  have q := turn_germ P U g.use.positive g.use.unit hb tr
  filter_upwards [boxes,a.eventually center,a.eventually rt,a.eventually q]
    with u hu y r c hw
  obtain ⟨W,k,e,b⟩ := r hw
  have z₁ := g.germ P U u hu hw (y hw) _ b xf c
  refine ⟨W,k,e,b,?_⟩
  filter_upwards [boxes,physical_price W u _ _ g.use.positive hu z₁] with x hx j
  exact (source_total P U u x _ t T X hu hx).trans j
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
