import WilsonArrayRelations
/-!
# Four fixed phases exactly recover the complex mixed spectral data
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

variable {p q : ℕ} {B : Set ℝ}


def phase : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

def polar (j : Fin 4) : Fin 2 → ℂ := ![1,phase j]

def phaseLaw (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))
    (p q : ℕ) (j : Fin 4) : FiniteMeasure ℝ :=
  distribution W g c ![p,q] (polar j)

def phaseCurve (W : ℕ → ℕ → ℝ → ℂ) (p q : ℕ) (j : Fin 4) :=
  spectrum W ![p,q] (polar j)

include g c in
lemma phase_law (p q : ℕ) (j : Fin 4) :
    Laplace (phaseLaw W g c p q j) (phaseCurve W p q j) :=
  distribution_law ![p,q] (polar j) g c

theorem polar_identity (p q : ℕ) (t : ℝ) :
    ∑ j, phase j / 4 * combo W ![p,q] (polar j) t = W p q t - 1 := by
  simp [combo,polar,phase,Fin.sum_univ_succ]
  linear_combination
    ((W q p t - W p q t)/2) * Complex.I_sq

include g in
theorem phase_sum (p q : ℕ) (v : t ∈ interval) :
    ∑ j, phase j / 4 * (phaseCurve W p q j t : ℂ) = W p q (1/2+t) - 1 := by
  refine Eq.trans ?_ (polar_identity _ _ _)
  refine sum_congr rfl (fun j _ => congrArg (phase j / 4 * ·) ?_)
  have y := prof_combo ![p,q] (polar j) g (t:=1/2+t) ⟨by linarith [v.1],by linarith [v.2]⟩
  rw [prof,Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left] at y
  exact y

#print axioms phase_law
#print axioms polar_identity
#print axioms phase_sum
end YMCS.Torus.WilsonLoop.Profile.Quadrature
