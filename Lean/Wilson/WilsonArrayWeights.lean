import WilsonPlaceMove
import WilsonMomentAlive
/-!
# Testing the entire mixed kernel with arbitrary finite complex superpositions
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


def combo (W : ℕ → ℕ → ℝ → ℂ) (L : I → ℕ) (z : I → ℂ) (t : ℝ) :=
  ∑ i, ∑ j, z i * conj (z j) * (W (L i) (L j) t - 1)

include c in
lemma combo_continuous : ContinuousOn (combo W L z) (Set.Ioo 0 1) := by
  unfold combo
  exact continuousOn_finsetSum _ (fun _ _ => continuousOn_finsetSum _
    (fun _ _ => continuousOn_const.mul ((c _ _).sub continuousOn_const)))

include g in
lemma combo_nonneg (v : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ combo W L z t := by
  have h := g L (fun _ => t/2) (fun _ => ⟨by linarith [v.1],by linarith [v.2]⟩) z
  simp_rw [add_halves] at h
  exact h

def prof (W : ℕ → ℕ → ℝ → ℂ) (L : I → ℕ) (z : I → ℂ) (t : ℝ) :=
  1 + (combo W L z t).re

include g in
theorem prof_combo (v : t ∈ Set.Ioo (0:ℝ) 1) :
    (prof W L z t:ℂ) - 1 = combo W L z t := by
  rw [prof,Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left]
  apply Complex.ext
  · simp
  simpa using (Complex.nonneg_iff.mp (combo_nonneg L z g v)).2

include c in
theorem prof_continuous : ContinuousOn (prof W L z) (Set.Ioo 0 1) :=
  continuousOn_const.add (Complex.continuous_re.comp_continuousOn (combo_continuous L z c))

#print axioms combo
#print axioms combo_continuous
#print axioms combo_nonneg
#print axioms prof_combo
#print axioms prof_continuous
end YMCS.Torus.WilsonLoop.Profile.Quadrature
