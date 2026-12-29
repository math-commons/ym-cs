import WilsonArrayWeights
/-!
# Reflection positivity of each superposition without a scalar time-reversal hypothesis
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
variable {W : ℕ → ℕ → ℝ → ℂ} (L : I → ℕ) (z : I → ℂ)
    (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))


include g in
theorem prof_centered : Centered (prof W L z) := by
  intro A _ d h v
  have u := g (fun x : A × I => L x.2) (fun x => d x.1) (fun x => h x.1)
    (fun x => v x.1 * z x.2)
  refine u.trans_eq ?_
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  have e : d a + d b ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨add_pos (h a).1 (h b).1,by linarith only [(h a).2,(h b).2]⟩
  rw [prof_combo L z g e,combo]
  simp only [mul_sum,map_mul]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

structure Valid (G : ℝ → ℝ) : Prop where
  continuous : ContinuousOn G (Set.Ioo 0 1)
  positive : Centered G

include g c in
theorem prof_valid : Valid (prof W L z) :=
  ⟨prof_continuous L z c,prof_centered L z g⟩

lemma Valid.nneg (d : Valid G) (v : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ G t - 1 := by
  have h := LinkRP.diag_pos (d.positive (fun _ : Fin 1 => t/2)
    (fun _ => ⟨by linarith [v.1],by linarith [v.2]⟩)) 0
  simpa only [add_halves,Complex.sub_re,Complex.one_re,Complex.ofReal_re] using
    (Complex.nonneg_iff.mp h).1

#print axioms prof_centered
#print axioms Valid
#print axioms prof_valid
#print axioms Valid.nneg
end YMCS.Torus.WilsonLoop.Profile.Quadrature
