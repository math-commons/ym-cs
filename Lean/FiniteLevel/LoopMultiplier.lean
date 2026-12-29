import LoopHolonomy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!
# Real scalar insertions on spaces of square-integrable states with arbitrary fibers
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Insertion (X : Type) [MeasurableSpace X] where
  eval : X → ℂ
  meas : Measurable eval
  bound : ∀ x, ‖eval x‖ ≤ 1
  real : ∀ x, star (eval x) = eval x

namespace Insertion
variable (A B : Insertion X) (μ : Measure X)

lemma dominates (x : X) (z : E) : ‖A.eval x • z‖ ≤ ‖z‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.bound x)

lemma mem (f : Lp E 2 μ) : MemLp (fun x => A.eval x • f x) 2 μ :=
  (Lp.memLp f).mono (A.meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall (fun x => A.dominates x _))

def run (f : Lp E 2 μ) : Lp E 2 μ := (A.mem μ f).toLp _

lemma run_ae (f : Lp E 2 μ) : ∀ᵐ x ∂μ, A.run μ f x = A.eval x • f x :=
  (A.mem μ f).coeFn_toLp

variable (E)

def linear : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ where
  toFun := A.run μ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [A.run_ae μ (f+g),Lp.coeFn_add f g,
      Lp.coeFn_add (A.run μ f) (A.run μ g),A.run_ae μ f,A.run_ae μ g] with x h i j k l
    simp only [h,i,j,Pi.add_apply,smul_add,k,l]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [A.run_ae μ (c • f),Lp.coeFn_smul c f,
      Lp.coeFn_smul c (A.run μ f),A.run_ae μ f] with x h i j k
    simp only [RingHom.id_apply,h,i,j,Pi.smul_apply,k,smul_comm (A.eval x) c]

lemma contract (f : Lp E 2 μ) : ‖A.linear E μ f‖ ≤ 1*‖f‖ := by
  rw [one_mul]
  change ‖A.run μ f‖ ≤ ‖f‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [A.run_ae μ f] with x h
  rw [h]
  exact A.dominates x _

def operator : Lp E 2 μ →L[ℂ] Lp E 2 μ := (A.linear E μ).mkContinuous 1 (A.contract E μ)

lemma apply_ae (f : Lp E 2 μ) : ∀ᵐ x ∂μ, A.operator E μ f x = A.eval x • f x :=
  A.run_ae μ f

theorem norm_le : ‖A.operator E μ‖ ≤ 1 :=
  (A.operator E μ).opNorm_le_bound zero_le_one (A.contract E μ)

theorem selfadjoint [CompleteSpace E] : IsSelfAdjoint (A.operator E μ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (A.operator E μ f) g = inner ℂ f (A.operator E μ g)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.apply_ae E μ f,A.apply_ae E μ g] with x h j
  rw [h,j,inner_smul_left,inner_smul_right]
  exact congrArg (· * inner ℂ (f x) (g x)) (A.real x)

theorem commute : Commute (A.operator E μ) (B.operator E μ) := by
  show A.operator E μ * B.operator E μ = B.operator E μ * A.operator E μ
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change ↑↑(A.operator E μ (B.operator E μ f)) =ᵐ[μ] ↑↑(B.operator E μ (A.operator E μ f))
  filter_upwards [A.apply_ae E μ (B.operator E μ f),B.apply_ae E μ (A.operator E μ f),
    A.apply_ae E μ f,B.apply_ae E μ f] with x l r p q
  rw [l,r,p,q,smul_comm]

end Insertion

#print axioms Insertion.dominates
#print axioms Insertion.mem
#print axioms Insertion.run_ae
#print axioms Insertion.contract
#print axioms Insertion.apply_ae
#print axioms Insertion.norm_le
#print axioms Insertion.selfadjoint
#print axioms Insertion.commute

end YMCS.Torus.WilsonLoop
