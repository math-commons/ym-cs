import WilsonMomentBilateral
/-!
# Uniqueness on the thermal strip from any interior accumulation of real samples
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
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}


def interval := Set.Ioo (-(1/2):ℝ) (1/2)

def strip := {z : ℂ | z.re ∈ interval}

def Samples (G H : ℝ → ℝ) (t : ℝ) :=
  ∃ᶠ x in 𝓝[≠] t, G (1/2+x) = H (1/2+x)

theorem open_exp (p : Spectral G μ) : interval ⊆ interior (integrableExpSet id (bilateral μ)) :=
  interior_maximal (fun _ h => (laplace p h).1) isOpen_Ioo

theorem analytic_strip (p : Spectral G μ) :
    AnalyticOnNhd ℂ (complexMGF id (bilateral μ)) strip :=
  fun _ h => analyticAt_complexMGF (open_exp p h)

theorem strip_continuation (p : Spectral G μ) (q : Spectral H ν)
    (v : t ∈ interval) (e : Samples G H t) :
    Set.EqOn (complexMGF id (bilateral μ)) (complexMGF id (bilateral ν)) strip := by
  have s : Convex ℝ strip := (convex_Ioo _ _).linear_preimage Complex.reLm
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (analytic_strip p)
    (analytic_strip q) s.isPreconnected (z₀:=(t:ℂ)) v ?_
  have y : ∀ᶠ x in 𝓝[≠] t, x ∈ interval :=
    (isOpen_Ioo.eventually_mem v).filter_mono nhdsWithin_le_nhds
  have r := e.and_eventually y
  rw [frequently_iff_seq_forall] at r ⊢
  obtain ⟨x,a,b⟩ := r
  refine ⟨fun n => x n,?_,?_⟩
  · rw [tendsto_nhdsWithin_iff] at a ⊢
    exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp a.1,by simpa using a.2⟩
  intro n
  rw [complexMGF_ofReal,complexMGF_ofReal,(laplace p (b n).2).2,
    (laplace q (b n).2).2,(b n).1]

theorem bilateral_unique (p : Spectral G μ) (q : Spectral H ν)
    (v : t ∈ interval) (e : Samples G H t) : bilateral μ = bilateral ν := by
  apply Measure.ext_of_charFun
  ext x
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  exact strip_continuation p q v e (show (x:ℂ)*Complex.I ∈ strip by
    norm_num [strip,interval])

#print axioms Samples
#print axioms open_exp
#print axioms analytic_strip
#print axioms strip_continuation
#print axioms bilateral_unique
end YMCS.Torus.WilsonLoop.Profile.Quadrature
