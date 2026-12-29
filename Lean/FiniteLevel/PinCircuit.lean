import PinPatch
/-!
# Trace integration at an exactly prescribed starting wall
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm

namespace Step
variable (A : Step X G J) {n : ℕ}

variable [DecidableEq J]
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [Group X] [IsTopologicalGroup X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
variable [Group G] [MeasurableSpace G] [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

variable (K : Kernel X J) (x : X)

lemma pin_cycle (n : ℕ) :
    (∫ a, A.circuit (onOrbit x a) ∂periodic μ ν n) =
      ∫ a, A.joinTrace (A.mean ν) (onPath x a) ∂base μ ν n := by
  let f := fun z : Patch X G n × G =>
    trace (A.run (fst (onPath x z.1)) (lst (onPath x z.1)) z.2 * A.path (onPath x z.1))
  have c : Continuous f := by
    have p : Continuous (fun z : Patch X G n × G => onPath x z.1) :=
      (onPath_cont x).comp continuous_fst
    exact ((A.smooth ((continuous_apply _).comp p.fst)
      ((continuous_apply _).comp p.fst) continuous_snd).matrix_mul
        (A.path_cont.comp p)).matrix_trace
  rw [scatter (f:=fun a => A.circuit (onOrbit x a)) cycle_law
    (c.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun a => A.opening (onOrbit x a))]
  exact integral_congr_ae (Eventually.of_forall fun a => A.closing_mean (onPath x a))

lemma pin_shorten (n : ℕ) :
    (∫ a, A.joinTrace K (onPath x a) ∂base μ ν (n+1)) =
      ∫ a, A.joinTrace (K.join (A.mean ν) μ) (onPath x a) ∂base μ ν n := by
  let f := fun z : (Patch X G n × Patch X G 0) × G =>
    A.lastTrace K ((onPath x z.1.1,z.1.2),z.2)
  have c : Continuous f := (A.lastTrace_cont K).comp
    ((((onPath_cont x).comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd)
  have h := c.integrable_of_hasCompactSupport
    (μ:=((base μ ν n).prod (base μ ν 0)).prod ν) (.of_compactSpace _)
  have e (a : Patch X G (n+1)) : A.joinTrace K (onPath x a) =
      f (Torus.Bridge.Strip.separate (m:=n) (n:=0) rfl a) := by
    rw [lastTrace_eq,separate_set]
    rfl
  rw [scatter (f:=fun a => A.joinTrace K (onPath x a)) (sew_law (m:=n) (n:=0) rfl) h e,
    integral_prod _ h.integral_prod_left]
  exact integral_congr_ae (Eventually.of_forall fun a => A.last_site K (onPath x a))

theorem pin_fold (m n : ℕ) :
    (∫ a, A.joinTrace ((A.mean ν).iterate μ m) (onPath x a) ∂base μ ν n) =
      trace (((A.mean ν).iterate μ (m+n)).run x x) := by
  induction n generalizing m with
  | zero =>
    have e (a : Patch X G 0) : A.joinTrace ((A.mean ν).iterate μ m) (onPath x a) =
        trace (((A.mean ν).iterate μ m).run x x) := by
      change trace (((A.mean ν).iterate μ m).run (fst (onPath x a)) (fst (onPath x a)) * 1) = _
      rw [fst_set,Matrix.mul_one]
    simp only [e,integral_const,probReal_univ,one_smul,Nat.add_zero]
  | succ n ih =>
    rw [pin_shorten,show m + (n+1) = (m+1)+n by omega]
    exact ih (m+1)

theorem pinned (n : ℕ) :
    (∫ a, A.circuit (onOrbit x a) ∂periodic μ ν n) =
      trace (((A.mean ν).iterate μ n).run x x) := by
  rw [pin_cycle]
  simpa only [Nat.zero_add,Kernel.iterate] using (A.pin_fold (ν:=ν) (μ:=μ) x 0 n)

end Step

#print axioms Step.pin_cycle
#print axioms Step.pin_shorten
#print axioms Step.pin_fold
#print axioms Step.pinned

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
