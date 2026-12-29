import JetCoefficients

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


namespace VacuumDensity
open Schur.Window Schur.Window.Density
variable {N : Shape} (D₁ : Schur.Cov N) (e f : Site N × Axis) (k : Axis)
    (u : AngleSlot N → ℝ) (hu : Box u)

open Assembly
variable {A₁ : Field N → ℝ} (old : Solved τ N β D₁ A₁)
    {K₃ K₄ Q : ℝ}

def action (β : ℝ) (A : Field N → ℝ) (u : AngleSlot N → ℝ) (t : ℝ) :=
  (normalized 1 (normalizedAction β A) (t • u) : ℂ)

include old hu in
theorem correct :
    Tendsto (fun t : ℝ => action β A₁ u t / (t:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (SeriesGradient.total (density D₁) u)) := by
  obtain ⟨v,_,_,d⟩ := tower_properties (data old).2.1
  obtain ⟨p,c,_⟩ := Schur.history v
  rw [read_density D₁ u hu,← value D₁ u p one_pos c]
  have z := lift_jet (x := fun t : ℝ => t • atField 1 u) (zero_smul _ _) (ray_linear _)
  have k := (d _ _ z).const_mul (((1:ℝ)^2)⁻¹/(2*β))
  refine ((Complex.continuous_ofReal.tendsto _).comp k).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,action,normalized,normalizedAction,atField,map_smul,one_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

include hu in
lemma homogeneous (s : ℝ) (p : |s| ≤ 1) :
    SeriesGradient.total (density D₁) (s • u) = (s:ℂ)^2 * SeriesGradient.total (density D₁) u := by
  rw [read_density _ _ (Degrees.inside u hu p),read_density _ _ hu,
    ← Complex.ofReal_pow,← Complex.ofReal_mul]
  congr 1
  simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  ring

def MatchesDegree (d : ℕ) (β : ℝ) (A : Field N → ℝ) (F : Dens N) :=
  ∀ u, Box u → ∃ c, Jet.Expands (action β A u) c ∧
    ∀ s : ℝ, |s| ≤ 1 → SeriesGradient.total F (s • u) = (s:ℂ)^d * c d

def Priced (hr : 0 ≤ r) (K : ℝ) (d : ℕ) (β : ℝ) (A : Field N → ℝ) :=
  ∃ F, pays hr K F ∧ MatchesDegree d β A F

def full (V W : Dens N) (b : ℝ) : Dens N :=
  density D₁ + b • V + (b^2) • W

theorem full_price {V W : Dens N} (q : pays hr Q (density D₁))
    (g : pays hr K₃ V) (i : pays hr K₄ W) (p : 0 < b) (s : b ≤ 1) :
    pays hr (Q+K₃+K₄) (full D₁ V W b) := by
  intro x
  simp only [full,Pi.add_apply]
  refine (addCost _ _ _).trans (add_le_add ((addCost _ _ _).trans (add_le_add (q x) ?_)) ?_)
  · rw [Pi.smul_apply,scaleCost,abs_of_pos p]
    exact (mul_le_of_le_one_left (SpatialCost.nonneg _ _) s).trans (g x)
  rw [Pi.smul_apply,scaleCost,abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_left (SpatialCost.nonneg _ _) (pow_le_one₀ p.le s)).trans (i x)

end VacuumDensity
end Propagation
end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
