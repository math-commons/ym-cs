import WilsonArrayDuplex
/-!
# Positive finite bilateral Laplace laws on the entire thermal strip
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


structure Laplace (ρ : FiniteMeasure ℝ) (G : ℝ → ℝ) : Prop where
  moments : interval ⊆ integrableExpSet id (ρ:Measure ℝ)
  represents : ∀ t ∈ interval, mgf id (ρ:Measure ℝ) t = G t

theorem Duplex.law (p : Duplex G μ ν) :
    Laplace (lawOf μ ν) (fun t => G (1/2+t) - 1) := by
  have r (t : ℝ) (v : t ∈ interval) :
      t ∈ integrableExpSet id (lawOf μ ν : Measure ℝ) ∧
      mgf id (lawOf μ ν : Measure ℝ) t = G (1/2+t) - 1 := by
    have a := p.plus.direct (t:=t) (ε:=1) (by simpa using v.1)
    have b := p.minus.direct (t:=t) (ε:=-1) (by simpa using v.2)
    refine ⟨integrable_add_measure.mpr ⟨a.1,b.1⟩,?_⟩
    change (∫ x, Real.exp (t*x) ∂(half μ 1 + half ν (-1))) = _
    rw [integral_add_measure a.1 b.1,a.2,b.2,one_mul,neg_one_mul,p.read t v]
  exact ⟨fun _ h => (r _ h).1,fun _ h => (r _ h).2⟩

theorem Valid.laplace (w : Valid G) :
    ∃ ρ, Laplace ρ (fun t => G (1/2+t) - 1) := by
  obtain ⟨μ,ν,z⟩ := w.duplex
  exact ⟨_,z.law⟩

theorem Laplace.room (d : Laplace ρ G) :
    interval ⊆ interior (integrableExpSet id (ρ:Measure ℝ)) :=
  interior_maximal d.moments isOpen_Ioo

theorem Laplace.analytic (d : Laplace ρ G) : AnalyticOnNhd ℝ G interval := by
  intro t h
  exact (analyticAt_mgf (d.room h)).congr
    ((isOpen_Ioo.eventually_mem h).mono d.represents)

#print axioms Laplace
#print axioms Duplex.law
#print axioms Valid.laplace
#print axioms Laplace.room
#print axioms Laplace.analytic
end YMCS.Torus.WilsonLoop.Profile.Quadrature
