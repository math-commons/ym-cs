import QuadraticCoefficient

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

variable {V W₄ : Dens N} (p₃ : MatchesDegree 3 β A₁ V) (p₄ : MatchesDegree 4 β A₁ W₄)

lemma on_disk {f g k : ℝ → ℂ} (p : Jet.Contact 4 f g) (a : ∀ s, |s| ≤ 1 → k s = g s) :
    Jet.Contact 4 f k := by
  obtain ⟨⟨c,x⟩,q⟩ := p
  refine ⟨⟨c,fun s h => (a s h).trans (x s h)⟩,q.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with t h
  have y : |t| ≤ 1 := by simpa [Real.norm_eq_abs] using (le_of_lt (show dist t 0 < 1 from h))
  rw [a _ y]

include hu in
lemma formula (V W : Dens N) (b : ℝ) :
    SeriesGradient.total (full D₁ V W b) u = SeriesGradient.total (density D₁) u +
      (b:ℂ)*SeriesGradient.total V u + (b:ℂ)^2*SeriesGradient.total W u := by
  simp only [SeriesGradient.total,full,Pi.add_apply,Pi.smul_apply,eval_eq _ _ hu,map_add,map_smul,
    sum_add_distrib,Complex.real_smul,Complex.ofReal_pow,mul_sum]

include old p₃ p₄
theorem initial :
    JetOf 1 β A₁ (SeriesGradient.total (full D₁ V W₄ 1)) := by
  intro u hu
  obtain ⟨c,n,v⟩ := p₃ u hu
  obtain ⟨a,m,w⟩ := p₄ u hu
  obtain ⟨i,j,q⟩ := Jet.to_second c n (correct _ _ hu old)
  have z : Jet.Contact 4 (action β A₁ u) (Jet.poly 4 c) :=
    ⟨⟨c,fun _ _ => rfl⟩,n⟩
  refine on_disk z ?_
  intro s h
  rw [formula D₁ _ (Degrees.inside u hu h),Jet.terms _ i j,q,homogeneous _ _ hu s h,
    v s h,w s h,Jet.match_coefficients c n m 4 le_rfl]
  simp

omit old in
lemma rescaled (p : 0 < b) (e : b ≤ 1) (k : Box u) :
    SeriesGradient.total (full D₁ V W₄ b) u =
      (b^2)⁻¹ • SeriesGradient.total (full D₁ V W₄ 1) (b • u) := by
  have h : |b| ≤ 1 := by rwa [abs_of_pos p]
  obtain ⟨_,_,v⟩ := p₃ u k
  obtain ⟨_,_,w⟩ := p₄ u k
  have a := v 1 (by simp)
  have z := w 1 (by simp)
  rw [one_smul,Complex.ofReal_one,one_pow,one_mul] at a z
  rw [formula D₁ u k,formula D₁ _ (Degrees.inside u k h),homogeneous _ _ k b h,
    v b h,w b h,a,z,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_one]
  have h₁ : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  field_simp

theorem normalized_jet (p : 0 < b) (e : b ≤ 1) :
    JetOf b β A₁ (SeriesGradient.total (full D₁ V W₄ b)) := by
  have f := adjust_jet (initial D₁ old p₃ p₄) p e
  rw [mul_one] at f
  intro u hu
  exact on_disk (f u hu) fun s v => rescaled D₁ _ p₃ p₄ p e (Degrees.inside u hu v)

end VacuumDensity
end Propagation
end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
