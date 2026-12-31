import ParityThirdTower
/-!
# Gaussian conditioning along continuous linear lifts

The stage uses the actual centered standard Gaussian. The affine
translation depends on the coarse field and can be nonzero.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

namespace Average

def pushed (L : Z →L[ℝ] E) (a : E) : Average E where
  eval f := ∫ z, f (a + L z) ∂stdGaussian Z
  sub := by
    intro f g p q
    have ok {u : E → ℝ} (e : Poly u) : Integrable (fun z => u (a + L z)) (stdGaussian Z) :=
      ((e.split (ContinuousLinearMap.id ℝ E) L).right a).integrable _
    exact integral_sub (ok p) (ok q)
  const _ := by simp
  scale _ _ := integral_const_mul _ _

def image (L : Z →L[ℝ] E) : Average E where
  eval f := ∫ z, f (L z) ∂stdGaussian Z
  sub p q := integral_sub ((p.pull L).integrable _) ((q.pull L).integrable _)
  const _ := by simp
  scale _ _ := integral_const_mul _ _

def Agrees (μ ν : Average E) := ∀ {f}, Poly f → μ.eval f = ν.eval f

namespace Agrees
variable {μ ν : Average E} (e : μ.Agrees ν) {h f g : E → ℝ}
include e

theorem cov (a : Poly f) (b : Poly g) : μ.cov f g = ν.cov f g := by
  rw [Average.cov,Average.cov,e (a.mul b),e a,e b]

theorem third (c : Poly h) (a : Poly f) (b : Poly g) : μ.third h f g = ν.third h f g := by
  rw [Average.third,Average.third,e.cov c (a.mul b),e.cov c b,e.cov c a,e a,e b]
end Agrees
end Average

namespace Stage

def gaussian (L : F →L[ℝ] E) (H : Z →L[ℝ] E) : Stage E F where
  law y := Average.pushed H (L y)
  closed a := (a.split L H).average _

def compose (K : Stage E F) (J : Stage F G) : Stage E G where
  law y := K.lift (J.law y)
  closed a := J.closed (K.closed a)

theorem lift_agrees (K : Stage E F) {μ ν : Average F} (e : μ.Agrees ν) :
    (K.lift μ).Agrees (K.lift ν) :=
  fun {_} p => e (K.closed p)

theorem consecutive (K : Stage E F) (J : Stage F G) (μ : Average G)
    (h f g : E → ℝ) :
    ((K.compose J).lift μ).third h f g = (K.lift (J.lift μ)).third h f g := rfl

#print axioms Average.Agrees.third
#print axioms gaussian
#print axioms consecutive
end Stage
end YMCS.Curvature.Block.Matching
end
