import DiskEntries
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

structure Prepared (A₀ : Frame.Chart) (h : 0 < r) (D R E J₀ Λ q t η z : ℝ)
    (T : Fields M) (Y : Displacement l M) (V : SeriesMat l M) : Prop where
  disk : Disk t J₀
  front : ConversionAt Angular.test (t/2) T
  use : Budget A₀ l r D R E J₀ Λ q t η z
  price : Rows loc (rawMark l M) h.le (sizeAt l r D R E t) Y
  root : KernelRows.Rows (geo l M h.le) V (rootRate l r Λ q)

def shiftRows (A₀ : Frame.Chart) (T : Fields M) (Y : Displacement l M)
    (V : SeriesMat l M) (η t z : ℝ) :=
  Frame.change A₀ (base Y T) (gaussian T V z) η t

variable {A₀ T Y V h}
  (g : Prepared A₀ h D R E J₀ Λ q t η z T Y V)

include g
lemma Prepared.entry : Rows (rawMark l M) (rawMark l M) h.le 1 (Conversion.front T) :=
  front_cost h.le g.use.conversion T g.front g.disk

include dr
lemma Prepared.base_cost :
    Rows (markAt l M) (mix l M) hs (sizeAt l r D R E t) (base Y T) :=
  base_price h.le Y hs dr T g.entry g.price

lemma Prepared.gaussian_cost :
    Rows (markAt l M) (mix l M) hs (z*rootRate l r Λ q) (gaussian T V z) :=
  gaussian_price h.le hs dr T V g.entry g.root g.use.noise

lemma Prepared.price_at :
    Rows (Conversion.expand ∘ marks l M) (mix l M) hs (1/8) (shiftRows A₀ T Y V η t z) :=
  Frame.change_cost A₀ _ _ hs (g.base_cost hs dr) (g.gaussian_cost hs dr)
    g.use.near g.use.short (mul_nonneg g.use.noise (rate_pos _ _ _ _).le)
    g.use.positive g.use.unit g.use.thin

include hs
lemma Prepared.zero_at (v : InputValue M) :
    ∀ j, evaluate (Conversion.atZero v l) (shiftRows A₀ T Y V η t z j) = 0 :=
  Frame.change_zero A₀ _ _ hs (g.base_cost hs dr) (g.gaussian_cost hs dr)
    g.use.near g.use.short v (fun i => gaussian_zero i T V v)

omit dr hs in
theorem Prepared.lifted (flex : Flexible r L X T U₀ U₁)
    {m₁ H₁ : ℝ} (a : Scale l m₁ H₁) (le : a.r ≤ r*(1/l.val)) :
    let d := shiftRows A₀ T Y V η t z
    TwoFields.accepts a (TwoFields.corners l M) (updated L X T U₀ d) ∧
    ∀ v : InputValue M, TwoFields.agreesAtZero (updated L X T U₀ d)
      (Conversion.coord v) (fun _ => v.le _) U₁ v := by
  have p := a.disk.data.pos.le
  exact flex a le _ (fun i => (g.price_at p le i).trans (by norm_num)) (g.zero_at p le)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
