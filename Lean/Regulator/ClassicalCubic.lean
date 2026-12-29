import CubicSum

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)} {V : Field M}
    {τ : ℝ} (W : Form (bare l M τ energy V U))


lemma wave_scale (u : Slot l M → ℝ) (x : ℝ) :
    wave (x • u) = x • wave u := rfl

lemma wave_zero : wave (0 : Slot l M → ℝ) = 0 := rfl

lemma offset_scale {F : Space2 l M → ℝ} (B : Form F)
    (y : ℝ) (X : Modes l M) (x : ℝ) :
    offset B y (x • X) = x • offset B y X := by
  have e : (WithLp.toLp 2 (x • X) : Space2 l M) = x • WithLp.toLp 2 X := rfl
  rw [offset,offset,e,map_smul,smul_comm]

lemma offset_zero {F : Space2 l M → ℝ} (B : Form F) (y : ℝ) :
    offset B y 0 = 0 := by
  rw [offset,show (WithLp.toLp 2 (0 : Modes l M) : Space2 l M) = 0 from rfl,map_zero,smul_zero]

def length2 (u : Slot l M → ℝ) := ‖(WithLp.toLp 2 (wave u) : Space2 l M)‖^2

def cost0 (τ : ℝ) (V : Field M) (U : Field (fine l M)) :=
  l.val * energy U + distance l M U V / τ

lemma bare_zero : bare l M τ energy V U 0 = cost0 τ V U := by
  rw [bare,show (0 : Space2 l M).ofLp = 0 from rfl,still]
  rfl

theorem cubic_value {L : Origin l M → HighSeries l M} {z : ℝ}
    (a : Expansion s W τ z V U L)
    (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) :
    ∑ i, evaluate (unitPoint u h) (fromDegree 3 (L i)) =
      Complex.ofReal (cost0 τ V (shifted W U (s.σ*z) u) - cost0 τ V U - (s.σ*z)^2 * length2 u / 2) := by
  let y := offset W (s.σ*z) (wave u)
  let f (x : ℝ) := bare l M τ energy V U (x • y)
  have p := W.second y
  rw [show y = offset W (s.σ*z) (wave u) from rfl,form_square] at p
  have t : Tendsto (fun x => 2 * (f x - f 0) / x^2) (𝓝[≠] 0)
      (𝓝 ((s.σ*z)^2 * length2 u)) := by
    simpa only [f,zero_smul,y,length2] using p
  have v (x : ℝ) (hx : |x| ≤ 1) := a.exact_value (x • u) (YMCS.Degrees.inside u h hx)
  simp only [wave_scale,offset_scale] at v
  have d := subtract_three L u h f _ t v
  simp only [f,one_smul,zero_smul,bare_zero] at d
  rw [d]
  simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
  rfl


end
end YMCS.Torus.Vacuum.Slice
