import WilsonArrayLaplace
/-!
# Local equality determines all directed spectral measures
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

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}

variable {ρ σ : FiniteMeasure ℝ}


variable (p : Laplace ρ G)
include p

theorem Laplace.strip :
    AnalyticOnNhd ℂ (complexMGF id (ρ:Measure ℝ)) Quadrature.strip :=
  fun _ h => analyticAt_complexMGF (p.room h)

theorem Laplace.continue (q : Laplace σ H)
    (v : t ∈ interval) (e : ∃ᶠ x in 𝓝[≠] t, G x = H x) : ρ = σ := by
  have a : Set.EqOn (complexMGF id (ρ:Measure ℝ))
      (complexMGF id (σ:Measure ℝ)) Quadrature.strip := by
    have s : Convex ℝ Quadrature.strip := (convex_Ioo _ _).linear_preimage Complex.reLm
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq p.strip q.strip
      s.isPreconnected (z₀:=(t:ℂ)) v ?_
    have y : ∀ᶠ x in 𝓝[≠] t, x ∈ interval :=
      (isOpen_Ioo.eventually_mem v).filter_mono nhdsWithin_le_nhds
    have r := e.and_eventually y
    rw [frequently_iff_seq_forall] at r ⊢
    obtain ⟨x,a,b⟩ := r
    refine ⟨fun n => x n,?_,?_⟩
    · rw [tendsto_nhdsWithin_iff] at a ⊢
      exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp a.1,by simpa using a.2⟩
    intro n
    rw [complexMGF_ofReal,complexMGF_ofReal,p.represents _ (b n).2,
      q.represents _ (b n).2,(b n).1]
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  ext x
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  exact a (show (x:ℂ)*Complex.I ∈ Quadrature.strip by norm_num [Quadrature.strip,interval])

theorem Laplace.unique (q : Laplace σ G) : ρ = σ :=
  p.continue q (t:=0) (by norm_num [interval]) (.of_forall (fun _ => rfl))

theorem Laplace.congr (e : Set.EqOn G H interval) : Laplace ρ H :=
  ⟨p.moments,fun _ h => (p.represents _ h).trans (e h)⟩

#print axioms Laplace.strip
#print axioms Laplace.continue
#print axioms Laplace.unique
#print axioms Laplace.congr
end YMCS.Torus.WilsonLoop.Profile.Quadrature
