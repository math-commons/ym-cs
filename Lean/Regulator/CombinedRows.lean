import WeightedRepresentation

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow Scalar
open scoped Classical
noncomputable section

variable {H : Shape} {ρ s L : ℝ} {hs : 0 < s} {D : Domain H}
    {a e p : Family H}

/-- Only the log additions from the conditioned integrals enter here.
The real part is taken on real evaluations, after linear combination. -/
def contrast (a e p : Family H) : Family H := a + (-1/2:ℝ) • (e+p)

lemma contrast_value (a e p : Family H) {u : RealAngles H} (h : fitsUnit u) (i : Site H) :
    Scalar.value (contrast a e p i) u =
      Scalar.value (a i) u + (-1/2:ℝ) • (Scalar.value (e i) u + Scalar.value (p i) u) := by
  simp only [contrast,Pi.add_apply,Pi.smul_apply,← Scalar.read u _ h,map_smul,map_add]

theorem contrast_sum (a e p : Family H) {u : RealAngles H} (h : fitsUnit u) :
    (rowSum (contrast a e p) u).re =
      (rowSum a u).re - ((rowSum e u).re + (rowSum p u).re)/2 := by
  have g : rowSum (contrast a e p) u =
      rowSum a u + (-1/2:ℝ) • (rowSum e u + rowSum p u) := by
    simp only [rowSum,contrast_value _ _ _ h,sum_add_distrib,← Finset.smul_sum]
  rw [g]
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

def Prepared (hs : 0 < s) (ρ : ℝ) (D : Domain H) (L : ℝ) (a : Family H) :=
  Stored hs ρ L a ∧ Invariant D ρ a

theorem contrast_bound (fa : Prepared hs ρ D L a) (fe : Prepared hs ρ D L e)
    (fp : Prepared hs ρ D L p) :
    Prepared hs ρ D (2*L) (contrast a e p) := by
  have b : Invariant D ρ (contrast a e p) := by
    intro u w h i
    rw [contrast_value _ _ _ h.1,contrast_value _ _ _ h.2.1,
      fa.2 u w h,fe.2 u w h,fp.2 u w h]
  refine ⟨⟨fun i => ?_,fun i => ?_,b.germ⟩,b⟩
  · rw [contrast,Pi.add_apply,Pi.smul_apply,Pi.add_apply]
    refine (addCost _ _ _).trans ?_
    rw [scaleCost,show |(-1/2:ℝ)| = 1/2 by norm_num]
    have f := (addCost _ _ _).trans (add_le_add (fe.1.1 i) (fp.1.1 i))
    linarith only [f,fa.1.1 i]
  rw [contrast_value _ _ _ (show fitsUnit (0 : RealAngles H) from fun j => by simp),
    fa.1.2.1,fe.1.2.1,fp.1.2.1,zero_add,zero_add,smul_zero]

end
end YMCS.AnalyticHistory
