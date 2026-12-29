import WilsonMomentTilt
/-!
# Removing a positive tilt even for negative thermal powers
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}

def density (δ : ℝ) (x : Band) : ℝ≥0 :=
  ⟨(x:ℝ)^δ,Real.rpow_nonneg x.2.1 _⟩

lemma density_measurable (p : 0 < δ) : Measurable (density δ) :=
  (smooth_kernel p.le).measurable.subtype_mk

lemma density_bound (p : 0 < δ) (x : Band) :
    (density δ x : ℝ≥0∞) ≤ 1 := by
  rw [← ENNReal.coe_one,ENNReal.coe_le_coe,← NNReal.coe_le_coe]
  exact Real.rpow_le_one x.2.1 x.2.2 p.le

def untilt (p : 0 < δ) (ν : FiniteMeasure Band) : FiniteMeasure Band :=
  ⟨(ν:Measure Band).withDensity (fun x => density δ x),by
    apply isFiniteMeasure_of_le (ν:Measure Band)
    have y : (fun x : Band => (density δ x:ℝ≥0∞)) ≤ᵐ[(ν:Measure Band)] 1 :=
      Eventually.of_forall (density_bound p)
    simpa only [withDensity_one] using withDensity_mono y⟩

lemma density_mul (p : 0 < δ) (e : 0 < δ+t) (x : Band) :
    density δ x • (x.val ^ t) = x.val ^ (δ+t) := by
  change x.val^δ * x.val^t = _
  rcases x.2.1.eq_or_lt with y|y
  · rw [← y,Real.zero_rpow p.ne',zero_mul,Real.zero_rpow e.ne']
  exact (Real.rpow_add y _ _).symm

lemma undo_heat (ν : FiniteMeasure Band) (p : 0 < δ) (e : 0 < δ+t) :
    heat (untilt p ν) t = heat ν (δ+t) := by
  unfold heat
  change (∫ x, x.val ^ t ∂(ν:Measure Band).withDensity (fun x => density δ x)) = _
  rw [integral_withDensity_eq_integral_smul (density_measurable p)]
  simp_rw [density_mul p e]

lemma integrable_untilt (ν : FiniteMeasure Band) (p : 0 < δ) (e : 0 < δ+t) :
    Integrable (fun x : Band => x.val ^ t) (untilt p ν : Measure Band) := by
  apply (integrable_withDensity_iff_integrable_smul (density_measurable p)).mpr
  simp_rw [density_mul p e]
  exact (smooth_kernel e.le).integrable_of_hasCompactSupport (.of_compactSpace _)

#print axioms density_measurable
#print axioms density_bound
#print axioms untilt
#print axioms undo_heat
#print axioms integrable_untilt
end YMCS.Torus.WilsonLoop.Profile.Quadrature
