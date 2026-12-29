import WilsonArrayKernel
/-!
# Reversing the energy sends a superposition to its conjugate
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

open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ} (L : I → ℕ) (u : I → ℂ)
    (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))

variable {p q : ℕ} {B : Set ℝ}


theorem Laplace.turn {ρ : FiniteMeasure ℝ} (d : Laplace ρ G) :
    Laplace (ρ.map (fun x => -x)) (fun t => G (-t)) := by
  have e (t : ℝ) (h : t ∈ interval) : -t ∈ interval :=
    ⟨by linarith [h.2],by linarith [h.1]⟩
  constructor
  · intro t h
    change Integrable (fun x => Real.exp (t*x)) ((ρ:Measure ℝ).map (fun x => -x))
    apply (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr
    have u : Integrable (fun x => Real.exp (-t*x)) (ρ:Measure ℝ) := d.moments (e t h)
    simpa [Function.comp_def] using u
  intro t h
  rw [← d.represents _ (e t h),mgf,FiniteMeasure.toMeasure_map,integral_map
    measurable_neg.aemeasurable (by fun_prop)]
  simp [mgf]

variable (v : ∀ i j, ∀ t ∈ Set.Ioo (0:ℝ) 1, W i j (1-t) = W j i t)

include v in
lemma spectrum_turn (h : t ∈ interval) :
    spectrum W L u (-t) = spectrum W L (fun i => conj (u i)) t := by
  have z : 1/2+t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
  unfold spectrum combo
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [show 1/2+ -t=1-(1/2+t) by ring,v _ _ _ z,starRingEnd_self_apply,mul_comm (u j)]

include g c v in
theorem law_turn :
    (distribution W g c L u).map (fun x => -x) =
      distribution W g c L (fun i => conj (u i)) :=
  ((distribution_law L u g c).turn.congr
    (fun _ h => spectrum_turn L u v h)).unique (distribution_law _ _ _ _)

#print axioms Laplace.turn
#print axioms spectrum_turn
#print axioms law_turn
end YMCS.Torus.WilsonLoop.Profile.Quadrature
