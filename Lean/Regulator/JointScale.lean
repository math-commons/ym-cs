import MotionRatio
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

structure Setup (l : ℕ+) (r : ℝ) (s₁ : Scale l m₁ H₁) where
  same : s₁.r ≤ r*(1/l.val)
  radius : ℝ
  pos : 0 < radius
  series : Axis → Series Axis
  law : ScoreRows.Recipe (s₁.σ/2) radius series

theorem setup (l : ℕ+) (h : 0 < r) (m₀ : 0 < m₁) (p : 0 < H₁) :
    ∃ S : Scale l m₁ H₁, Nonempty (Setup l r S) := by
  obtain ⟨s⟩ := choose_scale l m₀ p
  have e := s.disk.data.pos
  let v := min s.r (r*(1/l.val))
  have w : 0 < v := lt_min e (by positivity)
  let S : Scale l m₁ H₁ := { s with
    r := v
    disk := WilsonFree.smaller s.disk w (min_le_left _ _)
    rate := (min_le_left _ _).trans s.rate }
  obtain ⟨d,b,F,j⟩ := ScoreRows.recipe (half_pos S.window.hp)
  exact ⟨S,⟨⟨min_le_right _ _,d,b,F,j⟩⟩⟩

variable {s₁} (A₁ : Setup l r s₁)
structure Room (A₁ : Setup l r s₁) (D R E Λ q t z : ℝ) : Prop where
  center : sizeAt l r D R E t ≤ A₁.radius
  noise : z*rootRate l r Λ q ≤ s₁.σ/2
  haar : z*rootRate l r Λ q ≤ 1/4

def RoomFor (A₁ : Setup l r s₁) (D R E Λ q κ ρ : ℝ) :=
  ∀ t, 0 < t → t ≤ ρ → ∀ z, 0 ≤ z → z ≤ κ*t → Room A₁ D R E Λ q t z

theorem make_room (D R E Λ q κ : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), RoomFor A₁ D R E Λ q κ ρ := by
  have u (x : ℝ) {a : ℝ} (p : 0 < a) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ * |x| ≤ a :=
    mem_nhdsWithin_of_mem_nhds (((continuous_id.mul continuous_const).tendsto
      (0:ℝ)).eventually (ge_mem_nhds (by simpa : (0:ℝ) * |x| < a)))
  filter_upwards [u (E+upper l r D R/8) A₁.pos,
    u (κ*rootRate l r Λ q) (lt_min (half_pos s₁.window.hp) (by norm_num : (0:ℝ) < 1/4))]
    with ρ a b t ht lt z _ e
  have v (x : ℝ) := (mul_le_mul_of_nonneg_left (le_abs_self x) ht.le).trans
    (mul_le_mul_of_nonneg_right lt (abs_nonneg x))
  have k := mul_le_mul_of_nonneg_right e (rate_pos l r Λ q).le
  rw [mul_comm κ t,mul_assoc] at k
  have j := le_min_iff.mp (k.trans ((v _).trans b))
  exact ⟨(v _).trans a,j.1,j.2⟩
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
