import TurnedArgument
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

def inserted (A₀ : Frame.Chart) (T : Fields M) (X : Displacement l M) (V : SeriesMat l M)
    (B : Branch l M β τ A) (η t z : ℝ) := shiftRows A₀ T (rawSeries B t η X) V η t z

include g in
lemma Prepared.conversion : Rows (fineMark M) (fineMark M) h.le 1 T :=
  fun j => (test_cost h.le T g.front g.disk j).trans g.use.conversion

include point g ev
lemma Prepared.increment :
    let w := enter t u
    let b := selected B (atField t w)
    let v := z • O (vector x)
    evaluate (unitPoint _ (both u x hu hx)) (inserted A₀ T X V B η t z (Sum.inl i)) =
      ((4*η*t)⁻¹ * (turn b v - b) i.1 i.2 : ℝ) := by
  have p := h.le
  have d : 0 ≤ r*(1/l.val) := by positivity
  let k := le_refl (0:ℝ)
  have e (j) :
      evaluate (unitPoint _ (both u x hu hx)) (base (rawSeries B t η X) T j) =
        (selected B (atField t (enter t u)) j.1 j.2:ℂ) :=
    (read_base p u x k d T g.entry g.front hu hx hw _).trans (point j)
  have f := fun j => read_gaussian (z := z) p u x j k d T V g.entry g.front hu hx hw O ev
  have b := Frame.read_step i A₀ _ _ k (g.base_cost k d) (g.gaussian_cost k d) g.use.near
    g.use.short _ _ _ e f
  rw [inserted,shiftRows,Frame.change,Sum.elim_inl,Pi.smul_apply,map_smul,b,
    Complex.real_smul,← Complex.ofReal_mul]
  rfl

theorem Prepared.read :
    ∀ i, evaluate (unitPoint _ (both u x hu hx)) (unpack X T (inserted A₀ T X V B η t z) i) =
      (argument (enter t u) (pointAt B t η (enter t u) (z • O (vector x))) i:ℂ) := by
  have st := fun j => stationary_value B j g.use.positive g.use.unit X _ hw point
  have b (j) := read_packed h.le g.front u hu _ g.conversion le_rfl hw st j
  have d (j) : evaluate (unitPoint _ (both u x hu hx)) (subst (packed X T j) Conversion.ext) =
      (((1/4:ℝ) • argument (enter t u) (displacement B t η (enter t u))) j:ℂ) :=
    (YMCS.Jacobian.read_series Conversion.ext
      (row_norm _ _ _ _ (outer (l := l) (M := M) (le_refl 0))) _ hu
      (fun i => by rw [Conversion.ext,atom_read,unitPoint,Occurrence.point]; rfl) _).trans (b j)
  intro i
  rw [unpack,Pi.smul_apply,map_smul,trialRows,map_add,d,Complex.real_smul]
  rcases i with i|i
  · rw [g.increment u x i hu hx hw point O ev]
    simp only [Pi.smul_apply,smul_eq_mul,argument,Sum.elim_inl,pointAt,Complex.ofReal_mul,
      Complex.ofReal_add,Complex.ofReal_inv]
    norm_num [_root_.mul_inv_rev] ; ring
  simp only [inserted,shiftRows,Frame.change,Sum.elim_inr,Pi.zero_apply,map_zero,
    add_zero,Pi.smul_apply,argument,smul_eq_mul,Complex.ofReal_mul]
  norm_num ; ring
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
