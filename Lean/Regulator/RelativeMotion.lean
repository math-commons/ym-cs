import JointScale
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

def RatioAt (k₁ : ℤ) (U : Field (fine l M)) (y : Space2 l M) (c : ℂ) :=
  determinant k₁ U ≠ 0 ∧ determinant k₁ (displace l M U y.ofLp) ≠ 0 ∧
    Complex.exp c = determinant k₁ (displace l M U y.ofLp) / determinant k₁ U

def RelativeRows {η : ℝ} {X : Displacement l M} (B : Branch l M β τ A) (t z : ℝ) (k₁ : ℤ) (V : SeriesMat l M)
    (L₁ : Site (fine l M) → Series (Letter l M)) :=
  ∀ u x, Box u → Box x → ∀ hw : Box (enter t u),
    (∀ j, evaluate (unitPoint _ hw) (rawSeries B t η X j) =
               (selected B (atField t (enter t u)) j.1 j.2:ℂ)) →
    ∀ O : Op l M, Jacobian.read (unitPoint _ hw) V = mat O →
      RatioAt k₁ (rawPoint (selected B (atField t (enter t u)))) (injection O z x)
        (mixedValue L₁ x u)

structure RelativeBound (s₁ : Scale l m₁ H₁) (k₁ : ℤ)
    (L₁ : Site (fine l M) → Series (Letter l M)) : Prop where
  price : ∀ j, cost (w (mix l M) s₁.disk.data.pos.le {locate j}) (L₁ j) ≤ Fermion.costAt s₁ k₁
  order : ∀ j n, deg (TwoFields.high n) ≤ 0 → AbsoluteSeries.entry n (L₁ j) = 0

include g room in
theorem Prepared.relative :
    ∃ L₁, RelativeBound s₁ k₁ L₁ ∧ RelativeRows (η := η) (X := X) B t z k₁ V L₁ := by
  let D := base (rawSeries B t η X) T
  let J := gaussian T V z
  let e := s₁.disk.data.pos.le
  have a : Rows (markAt l M) (mix l M) e A₁.radius D :=
    fun i => (g.base_cost e A₁.same i).trans room.center
  have b : Rows (markAt l M) (mix l M) e (s₁.σ/2) J :=
    fun i => (g.gaussian_cost e A₁.same i).trans room.noise
  obtain ⟨N,p⟩ := Fermion.make_pivot s₁ A₁.law A₁.pos D a
  refine ⟨Fermion.rows s₁ D J k₁ A₁.radius A₁.series N,
    ⟨Fermion.price s₁ D J k₁ p b,?_⟩,?_⟩
  · intro j n w
    rw [Fermion.rows,TwoFields.strip_coeff,if_neg (not_lt.mpr w)]
  intro u x hu hx hw point O ev
  have c (x) (hx : Box x) (j) :
      evaluate (unitPoint _ (both u x hu hx)) (D j) =
        (selected B (atField t (enter t u)) j.1 j.2:ℂ) :=
    (read_base h.le u x e A₁.same T g.entry g.front hu hx hw _).trans (point j)
  have f (x) (hx : Box x) (j) :
      evaluate (unitPoint _ (both u x hu hx)) (J j) = (injection O z x j.1 j.2:ℂ) :=
    read_gaussian h.le u x j e A₁.same T V g.entry g.front hu hx hw O ev
  exact Fermion.value u x s₁ A₁.law A₁.pos D J k₁ p a b _ (injection O z x) hu hx
    (c x hx) (f x hx) (c 0 (by simp [Box])) (fun j => by rw [f 0 (by simp [Box]),injection_zero]; simp)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
