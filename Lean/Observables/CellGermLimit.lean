import CellReadGerm

/-!
# A purely local power series criterion with gauge matching only at the germ
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}

variable {B : Branch l M β τ F} {x : Site (fine l M)}

open Filter Topology SeriesGradient
open scoped ContDiff
open Torus.Vacuum.Slice.Continuation Marked.XJ.Match.Compatible
open Torus.Vacuum.Germ AbsoluteComposition AbsoluteSeries RowSubstitution
variable {T : Torus.Field (fine l M) → ℝ} {E : Branch l M β τ T}
    {U : Torus.Field M → Torus.Field (fine l M)}

variable {G : AnglesAt l M} {S : EdgeRows l M} {Z : ℝ}


def SeriesAt (l : ℕ+) (τ Z μ r t : ℝ) :=
  ∀ hr : 0 ≤ r,
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Torus.Field (fine l M) → ℝ},
    Assembly.Inputs.Stage l τ n (fine l M) β C F → ∀ B : Branch l M β τ F,
    ∀ P S, Representative B P S μ (Z/l.val) →
    ∃ G : AnglesAt l M, PricedAngles l M r hr (chartFee Z/l.val) G ∧
      (∀ j, AbsoluteSeries.entry 0 (G j) = 0) ∧
      derived G = transposeRows S ∧ MatchesNear B t G

def UniformGerms (τ : ℝ) :=
  ∀ (l : ℕ+) (Z μ : ℝ), Odd l.val → 32 ≤ l.val → 0 ≤ Z → 0 < μ → chartFee Z ≤ l.val →
    Centre.AnalyticCentres l τ → NearZero (SeriesAt l τ Z μ)

lemma chart_of_series (b : chartFee Z ≤ l.val) (s : SingleChart p.t)
    (d : SeriesAt l τ Z μ p.s₂.r p.t) : Realization p Z μ := by
  intro M β F T B E U v P S h
  obtain ⟨n,C,o⟩ := v.origin
  obtain ⟨G,m,z,a,w⟩ := d p.s₂.disk.data.pos.le o B P S h
  have c : chartFee Z/l.val ≤ 1 := (div_le_one (by positivity)).mpr b
  obtain ⟨f,e⟩ := through_frame s v m c z w
  exact ⟨through p G,f,e,through_cost s m,(through_derivative s G).trans a⟩

theorem uniform_charts (v : UniformGerms τ) : UniformCharts τ := by
  intro l Z μ o hl hz hm b g
  obtain ⟨r,h,t⟩ := NearZero.both (v l Z μ o hl hz hm b g) chart_choice
  refine ⟨r,h,?_⟩
  intro y hy ry
  obtain ⟨d,e,w⟩ := t y hy ry
  refine ⟨d,e,?_⟩
  intro x hx dx k p j a
  obtain ⟨m,s⟩ := w x hx dx
  subst y x
  exact chart_of_series b s m

theorem clover_from_germs (ht : 0 < τ) (s : UniformLinks τ) (x : UniformGerms τ)
    (k : ℤ) {g R : ℝ} (hg : 0 < g) (hr : 0 < R) : FixedTorusLimit g k R :=
  clover_limit ht s (uniform_charts x) k hg hr

#print axioms chart_of_series
#print axioms uniform_charts
#print axioms clover_from_germs

end YMCS.Descent.Stokes
