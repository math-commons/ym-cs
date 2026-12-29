import FrameValue
import FrameChange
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

include h in
theorem uniform_unit (l : ℕ+) (D D₀ R : ℝ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ η, 0 < η → Window l r D D₀ R η → a₀ ≤ η := by
  by_cases p : 0 < D ∧ 0 < D₀
  · obtain ⟨p₁,p₂⟩ := p
    have v := shell_pos l h
    refine ⟨Real.sqrt (3*D*highShell l r/(4*D₀)),by positivity,?_⟩
    intro η u w
    exact Real.sqrt_le_iff.mpr ⟨u.le,(div_le_iff₀ (by positivity)).mpr
      (by linarith [w.2.2.1])⟩
  exact ⟨1,one_pos,fun η _ w => False.elim (p ⟨w.1,w.2.1⟩)⟩

def rootRate (l : ℕ+) (r Λ q : ℝ) :=
  max 1 ((Real.sqrt Λ)⁻¹ * diskCost (volumeCost l r) (ratioAt q))

lemma rate_pos (l : ℕ+) (r Λ q : ℝ) : 0 < rootRate l r Λ q :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

structure Budget (A₀ : Frame.Chart) (l : ℕ+) (r D R E J₀ Λ q t η z : ℝ) : Prop where
  positive : 0 < t
  unit : 0 < η
  conversion : J₀*t ≤ 1
  noise : 0 ≤ z
  near : sizeAt l r D R E t ≤ A₀.radius/2
  short : z*rootRate l r Λ q ≤ A₀.radius/2
  thin : A₀.radius⁻¹ * (z*rootRate l r Λ q) ≤ η*t/2

def Allows (A₀ : Frame.Chart) (l : ℕ+) (r D D₀ R E J₀ Λ q κ ρ : ℝ) :=
  ∀ t, 0 < t → t ≤ ρ → ∀ η, 0 < η → Window l r D D₀ R η →
  ∀ z, 0 ≤ z → z ≤ κ*t → Budget A₀ l r D R E J₀ Λ q t η z

include h in
theorem budgets (l : ℕ+) (D D₀ R E J₀ Λ q : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ), Allows A₀ l r D D₀ R E J₀ Λ q κ ρ := by
  obtain ⟨a₀,b,g⟩ := uniform_unit h l D D₀ R
  have p := A₀.pos
  have v := rate_pos l r Λ q
  let κ := A₀.radius * a₀ / (2*rootRate l r Λ q)
  have k : 0 < κ := by unfold κ; positivity
  refine ⟨κ,k,?_⟩
  have u (x : ℝ) {a : ℝ} (p : 0 < a) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ * |x| ≤ a :=
    mem_nhdsWithin_of_mem_nhds (((continuous_id.mul continuous_const).tendsto
      (0:ℝ)).eventually (ge_mem_nhds (by simpa : (0:ℝ) * |x| < a)))
  filter_upwards [u J₀ one_pos,u (E+upper l r D R/8) (half_pos p),
    u (κ*rootRate l r Λ q) (half_pos p)] with ρ h₁ h₂ h₃ t ht lt η a o z hz ze
  have y (x : ℝ) := mul_le_mul_of_nonneg_right lt (abs_nonneg x)
  have f := mul_le_mul_of_nonneg_right ze v.le
  refine ⟨ht,a,?_,hz,?_,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans ((y _).trans h₁)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans ((y _).trans h₂)
  · refine f.trans ?_
    rw [mul_comm κ t,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans ((y _).trans h₃)
  refine (mul_le_mul_of_nonneg_left f (inv_nonneg.mpr p.le)).trans ?_
  calc
    _ = a₀*t/2 := by unfold κ; field_simp
    _ ≤ _ := by gcongr; exact g η a o
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
