import WilsonArrayExpose
/-!
# Directed spectral quadrature without assuming time reversal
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


structure Duplex (G : ℝ → ℝ) (μ ν : FiniteMeasure Band) : Prop where
  plus : Branch μ
  minus : Branch ν
  read : ∀ t ∈ interval,
    heat μ t + heat ν (-t) = G (1/2+t) - 1

theorem Valid.duplex (w : Valid G) : ∃ μ ν, Duplex G μ ν := by
  obtain ⟨D,E,d,e⟩ := w.sides
  obtain ⟨μ,f,u,a,mD⟩ := e.mid (f:=atTop) le_rfl
  obtain ⟨ν,g,v,b,mE⟩ := d.mid a
  have y := mD.mono_left b
  have z := b.trans a
  refine ⟨μ,ν,e.branch z y,d.branch z mE,?_⟩
  intro t h
  rcases le_total 0 t with k|k
  · exact d.view z y mE k h.2
  have l := e.view z mE y (neg_nonneg.mpr k) (by linarith [h.1])
  rw [neg_neg,sub_neg_eq_add,add_comm] at l
  exact l

def lawOf (μ ν : FiniteMeasure Band) : FiniteMeasure ℝ :=
  ⟨half μ 1 + half ν (-1),by unfold half; infer_instance⟩

theorem Branch.direct (p : Branch μ) (h : -(1/2) < ε*t) :
    Integrable (fun x => Real.exp (t*x)) (half μ ε) ∧
    (∫ x, Real.exp (t*x) ∂half μ ε) = heat μ (ε*t) := by
  have r : (fun x => Real.exp (t*x)) ∘ energy ε =ᵐ[(μ:Measure Band)]
      (fun x : Band => x.val^(ε*t)) := by
    filter_upwards [p.positive] with x hx
    dsimp only [Function.comp_apply,energy]
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  unfold half
  constructor
  · exact (integrable_map_measure (by fun_prop) (meas_energy ε).aemeasurable).2
      ((p.moments _ h).congr r.symm)
  rw [integral_map (meas_energy ε).aemeasurable (by fun_prop)]
  exact integral_congr_ae r

#print axioms Duplex
#print axioms Valid.duplex
#print axioms lawOf
#print axioms Branch.direct
end YMCS.Torus.WilsonLoop.Profile.Quadrature
