import WilsonMomentDensity
import LoopTimeAuxCCUnique
/-!
# No midpoint escape and a single positive law for all interior lags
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

lemma clear (p : 0 < δ) (ν : FiniteMeasure Band) :
    ∀ᵐ x ∂(untilt p ν : Measure Band), 0 < x.val := by
  apply (ae_withDensity_iff (density_measurable p).coe_nnreal_ennreal).mpr
  refine Eventually.of_forall ?_
  intro x h
  exact x.2.1.lt_of_ne (fun e => h (ENNReal.coe_eq_zero.mpr
    (NNReal.eq (show x.val^δ = (0:ℝ) by rw [← e,Real.zero_rpow p.ne']))))

theorem realize [NeBot f] (g : Interior θ G) (d : Grids G D) (a : f ≤ atTop)
    (mid : Tendsto (Family D 0) f (𝓝 μ))
    (p : 0 < δ) (q : δ < 1/2) :
    ∃ ν, μ = untilt p ν ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
      heat ν (δ+t) + heat ν (δ+ -t) = 2*(G (1/2-t)-1) := by
  obtain ⟨ν,L,u,z,k⟩ := obtain_tilt g d a p q
  refine ⟨ν,?_,fun _ e b => expose (z.trans a) k g d e b q⟩
  apply Time.Charge.Aux.heat_unique
  intro n
  exact (relate (z.trans a) (mid.mono_left z) k p (Nat.cast_nonneg n)).trans
    (undo_heat ν p (add_pos_of_pos_of_nonneg p (Nat.cast_nonneg n))).symm

#print axioms clear
#print axioms realize
end YMCS.Torus.WilsonLoop.Profile.Quadrature
