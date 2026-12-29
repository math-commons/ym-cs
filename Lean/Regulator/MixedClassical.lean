import UnpackedMotion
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

variable (N : Changes l M)
  (xf : Rows loc (rawMark l M) hr (1/8) X)
  (tf : Rows (fineMark M) (fineMark M) hr 1 T)
  (nf : Rows (Conversion.expand ∘ marks l M) (mix l M) hs (1/8) N)

variable (iq : ∀ x, cost (w loc hr {Slice.corner l M x}) (P.quad x) ≤ R)
  (ir : jointPays hr δ P.rest)
  (iu : jointPays (add_nonneg hr hr) K U) (j₁ : Site M)

def energyRow (j : Site M) :=
  subst (fromDegree 2 (P.quad j)) (active X T N) +
  subst (P.rest j) (unpack X T N) + subst (U j) (trialRows X T N)

def source (t : ℝ) (j : Site M) :=
  (-(t^2)) • TwoFields.strip 2 (energyRow P U T X N j)

def weightAt {l : ℕ+} (hs : 0 ≤ s₀) (j : Site M) :=
  w (mix l M) hs {locate (start l j)}

include xf tf nf dr
lemma quad_price :
    cost (weightAt (l := l) hs j₁) (subst (fromDegree 2 (P.quad j₁)) (active X T N)) ≤
      cost (w loc hr {Slice.corner l M j₁}) (P.quad j₁) := by
  have k := active_price hr T X hs dr N xf tf nf
  have r := move (mix l M) hs loc hr {Slice.corner l M j₁} Conversion.expand
    (fromDegree 2 (P.quad j₁)) (active X T N) (expanding dr)
    (fun i => (k i).trans (by norm_num))
  rw [Set.image_singleton] at r
  exact r.trans (select_bound _ _ _)

include iq ir iu
lemma row_price :
    cost (weightAt (l := l) hs j₁) (energyRow P U T X N j₁) ≤ R + δ + K := by
  have a := move (mix l M) hs (marks l M) hr {Slice.corner l M j₁} Conversion.expand
    (P.rest j₁) (unpack X T N) (expanding dr) (unpack_price hr T X hs dr N xf tf nf)
  have b := move (mix l M) hs (marks l M) (add_nonneg hr hr) {Slice.corner l M j₁}
    Conversion.expand (U j₁) (trialRows X T N)
    (expanding (dr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) (by positivity))))
    (fun i => (compact_price hr T X hs dr N xf tf nf i).trans (by norm_num))
  rw [Set.image_singleton] at a b
  exact (addCost _ _ _).trans (add_le_add ((addCost _ _ _).trans (add_le_add
    ((quad_price hr P T X hs dr N xf tf nf j₁).trans (iq j₁)) (a.trans (ir j₁))))
    (b.trans (iu j₁)))

theorem source_price :
    cost (weightAt (l := l) hs j₁) (source P U T X N t j₁) ≤ t^2*(R + δ + K) := by
  rw [source,scaleCost,abs_neg,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((TwoFields.strip_bound _ _ _).trans
    (row_price hr P U T X hs dr N xf tf nf iq ir iu j₁)) (sq_nonneg _)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
