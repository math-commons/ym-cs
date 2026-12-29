import WilsonMomentSignal
/-!
# A two-lag witness suffices for strict connected signal at every interior separation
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


def Active (μ : FiniteMeasure Band) :=
  0 < (μ:Measure Band) {x | x.val < 1}

lemma active_iff (μ : FiniteMeasure Band) :
    Active μ ↔ ¬ ∀ᵐ x ∂(μ:Measure Band), x.val = 1 := by
  rw [Active,ae_iff,pos_iff_ne_zero]
  have e : {x : Band | x.val < 1} = {x : Band | ¬x.val = 1} := by
    ext x
    exact x.2.2.lt_iff_ne
  rw [e]

theorem strict_signal (p : Spectral G μ) (a : s ∈ interval) (b : t ∈ interval)
    (h : |s| < |t|) :
    G (1/2+s) < G (1/2+t) ↔ Active μ := by
  obtain ⟨d,r⟩ := signal p a b h
  rw [d.lt_iff_ne,active_iff,ne_eq,r]

theorem connected (p : Spectral G μ) (h : t ∈ interval) :
    1 < G (1/2+t) ↔ μ ≠ 0 := by
  obtain ⟨d,r⟩ := oscillation p h
  have v : 0 ≤ wave t := fun _ => (Real.cosh_pos _).le
  have e : Function.support (wave t) = Set.univ :=
    Set.eq_univ_of_forall (fun _ => (Real.cosh_pos _).ne')
  rw [← sub_pos,← r,integral_pos_iff_support_of_nonneg v d,e,pos_iff_ne_zero,
    ne_eq,Measure.measure_univ_eq_zero]
  exact not_congr (show (μ:Measure Band) = 0 ↔ μ = 0 from
    ⟨fun z => FiniteMeasure.toMeasure_injective z,fun z => by rw [z]; rfl⟩)

theorem Active.connected_all (p : Spectral G μ) (u : Active μ)
    (h : x ∈ Set.Ioo (0:ℝ) 1) : 1 < G x := by
  have a := connected p (t:=x-1/2) ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [show 1/2+(x-1/2) = x by ring] at a
  apply a.mpr
  intro z
  subst μ
  exact lt_irrefl _ (show (0:ℝ≥0∞) < 0 from u)

#print axioms active_iff
#print axioms strict_signal
#print axioms connected
#print axioms Active.connected_all
end YMCS.Torus.WilsonLoop.Profile.Quadrature
