import SeamStrips
/-!
# The shifted transfer on arbitrary open strips
A single application of the ordinary sewing map extends the translated
entrance by any positive number of unshifted slices.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix MeasureTheory Torus.Bridge Torus.Bridge.Strip WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.Operator
attribute [local instance] mENorm
variable {X G I J : Type} [TopologicalSpace X] [MeasurableSpace X] [Group X]
  [TopologicalSpace G] [Group G] [MeasurableSpace G]
  [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure G} {q n k : ℕ}
  {W : Open X G J ν}
variable (u : Motion q μ J) (T : Gate W I) (m : ℤ)
variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
  [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem sew_mean (n k : ℕ) :
    stripMean u T m (n+1+k) = T.value μ (n:=k) .empty * stripMean u T m n := by
  let F := fun z : (Patch X G n × Patch X G k) × G => stitch u T m z.1.1 z.1.2 z.2
  have p : Integrable F (((base μ ν n).prod (base μ ν k)).prod ν) :=
    (stitch_cont u T m).integrable_of_hasCompactSupport (.of_compactSpace _)
  have s : Integrable (strip u T m (n:=n)) (base μ ν n) :=
    (strip_cont u T m).integrable_of_hasCompactSupport (.of_compactSpace _)
  have d : Integrable (T.sealed (n:=k)) (base μ ν k) :=
    T.sealed_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have z : Integrable (fun a : Patch X G n × Patch X G k => T.sealed a.2 * strip u T m a.1)
      ((base μ ν n).prod (base μ ν k)) :=
    ((T.sealed_cont.comp continuous_snd).matrix_mul
      ((strip_cont u T m).comp continuous_fst)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [stripMean,scatter (sew_law (show n+1+k = n+1+k from rfl)) p
    (fun a => stitch_formula u T m rfl a),Gate.value,stripMean]
  simp only [F,stitch_average,Mask.empty,one_smul]
  exact matrix_pair s d z

lemma singleton_mean :
    stripMean u T m 0 = transferMatrix u T.Q W.M m := by
  have h : Continuous (entrance u T.Q W.M m) :=
    ((T.cont.matrix_mul W.m).matrix_mul continuous_const).matrix_mul
      (T.cont.comp (u.cont (-m))).matrix_conjTranspose
  rw [stripMean,transferMatrix,← rearranged (single_law (ν:=ν))
    (h.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [strip,start,entrance,Matrix.mul_assoc]
  rfl

lemma mean_iterate [DecidableEq I] (n : ℕ) :
    stripMean u T m n = T.heat μ ^ n * transferMatrix u T.Q W.M m := by
  cases n with
  | zero => rw [singleton_mean,pow_zero,Matrix.one_mul]
  | succ n =>
    have b := sew_mean u T m 0 n
    rw [show 0+1+n=n+1 by omega,T.powers,singleton_mean] at b
    exact b

end Momentum

#print axioms Momentum.sew_mean
#print axioms Momentum.singleton_mean
#print axioms Momentum.mean_iterate

end FiveBox
end YMCS.Marked.FiniteLevel
