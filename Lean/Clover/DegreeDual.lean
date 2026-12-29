import DegreeKernel
/-!
# The L² pairing with the last push is absolutely integrable
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

variable {J : Laws (fine l M)}

def joint (J : Laws (fine l M)) (I : Laws M) (β : ℝ) (U : Field (fine l M)) (V : Field M) :=
  (((Cut.whole l M).K β U V:ℂ)*I.a V)*conj (J.a U)

lemma int_joint (J : Laws (fine l M)) (I : Laws M) (p : 0 ≤ β) :
    Integrable (Function.uncurry (joint J I β)) ((prior (fine l M)).prod (prior M)) := by
  have a : Integrable (fun U => conj (J.a U)) (prior (fine l M)) :=
    J.ia.mono (Complex.continuous_conj.comp_aestronglyMeasurable J.ia.aestronglyMeasurable)
      (Eventually.of_forall fun U => by simp)
  have b := a.mul_prod I.ia
  have v (x : Field (fine l M) × Field M) :
      ‖((Cut.whole l M).K β x.1 x.2:ℂ)‖ ≤ 1/weight M β := by
    rw [Complex.norm_real]
    exact (Cut.whole l M).bound p x.1 x.2
  have m : Measurable fun x : Field (fine l M) × Field M =>
      ((Cut.whole l M).K β x.1 x.2:ℂ) :=
    Complex.continuous_ofReal.measurable.comp ((Cut.whole l M).measK β)
  refine (b.bdd_mul m.aestronglyMeasurable (Eventually.of_forall v)).congr ?_
  exact Eventually.of_forall fun x => by
    simp only [Function.uncurry,joint]
    ring

lemma dual (J : Laws (fine l M)) (p : 0 ≤ β) (V : Field M) :
    let I := J.out (Cut.whole l M) p
    (∫ U, joint J I β U V ∂prior (fine l M)) = (‖I.a V‖^2:ℝ) := by
  intro I
  have a (U : Field (fine l M)) :
      joint J I β U V = I.a V * conj ((Cut.whole l M).K β U V • J.a U) := by
    simp only [joint,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  simp only [a,integral_const_mul,integral_conj]
  change I.a V * conj (I.a V) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

#print axioms int_joint
#print axioms dual

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
