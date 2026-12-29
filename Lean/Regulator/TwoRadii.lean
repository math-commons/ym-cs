import PhysicalScale

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

open ClassicalTail AnalyticHistory
variable {s t : ℝ} (a : 0 < s) (b : s ≤ 1) (p : 0 < t) (e : t ≤ 1)

include a b p e
theorem scale_pair (u v : ℝ) (F : Series J) :
    u • dilate s (v • dilate t F) = (u*v) • dilate (s*t) F := by
  apply same
  intro m
  have f := mul_le_one₀ b p.le e
  simp only [dilate,AbsoluteSeries.scale,twist_entry (fun n => fit_power n a.le b),
    twist_entry (fun n => fit_power n p.le e),twist_entry (fun n => fit_power n
      (mul_pos a p).le f),Complex.real_smul]
  simp only [mul_pow,Complex.ofReal_mul]
  ring

theorem pair_energy (F : Series J) : energyAt s (energyAt t F) = energyAt (s*t) F := by
  rw [energyAt,energyAt,scale_pair a b p e,energyAt,mul_pow,mul_inv]

theorem pair_residual (F : Series J) :
    AnalyticHistory.residual s (AnalyticHistory.residual t F) = AnalyticHistory.residual (s*t) F := by
  have u := starts_iff.mp (order_cut F 2)
  rw [AnalyticHistory.residual,AnalyticHistory.residual,cutoff_smul,cutoff_dilate p e,u,scale_pair a b p e,
    AnalyticHistory.residual,mul_inv]

def boost (t : ℝ) (F : Series J) := (16:ℝ) • energyAt (4*t) F

omit a b e in
theorem boost_exact (u : 4*t ≤ 1) (F : Series J) :
    dilate (1/4) (boost t F) = energyAt t F := by
  rw [boost,energyAt,smul_smul,← one_smul ℝ (dilate _ _),
    scale_pair (by norm_num : (0:ℝ)<1/4) (by norm_num) (by positivity) u,
    show (1/4:ℝ)*(4*t) = t by ring,one_mul,energyAt,
    show 16*((4*t)^2)⁻¹ = (t^2)⁻¹ by field_simp; ring]

end
end YMCS.Degrees
