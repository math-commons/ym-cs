import SeamSewing
/-!
# Closing a strip after an integer translation
The closing bond ends on the translated first field. Its spin transport
appears on the left of the ordered product.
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

def closing (W : Open X G J ν) (a : Patch X G n) (v : G) :=
  Matrix.trace (u.spin m * W.P (u.shift (-m) (fst a)) (lst a) v * Strip.core W a)

def loop (W : Open X G J ν) (a : Orbit X G n) :=
  closing u m W (openAt a) (lastBond a)

lemma closing_cont :
    Continuous (fun z : Patch X G n × G => closing u m W z.1 z.2) := by
  have d := core_cont (n:=n) W
  have z := u.cont (-m)
  have p := W.p
  unfold closing fst lst
  fun_prop

lemma last_mean [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure ν]
    (a : Patch X G n) :
    (∫ v, closing u m W a v ∂ν) = Matrix.trace (strip u T m a) := by
  have p : Continuous (W.P (u.shift (-m) (fst a)) (lst a)) := W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have h := ((continuous_const (y:=u.spin m)).matrix_mul p |>.matrix_mul
    (continuous_const (y:=Strip.core W a))).integrable_of_hasCompactSupport
      (μ:=ν) (.of_compactSpace _)
  unfold closing
  rw [← mean_trace h,mean_sandwich (p.integrable_of_hasCompactSupport (.of_compactSpace _)),
    T.bond_mean,strip,start]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
  [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem close_mean (n : ℕ) :
    Matrix.trace (stripMean u T m n) =
      ∫ a, loop u m W a ∂periodic μ ν n := by
  have d := (closing_cont u m (W:=W) (n:=n)).integrable_of_hasCompactSupport
    (μ:=(base μ ν n).prod ν) (.of_compactSpace _)
  have h := (strip_cont u T m (n:=n)).integrable_of_hasCompactSupport
    (μ:=base μ ν n) (.of_compactSpace _)
  rw [stripMean,mean_trace h,scatter (f:=loop u m W) cycle_law d (fun _ => rfl)]
  exact integral_congr_ae (Eventually.of_forall fun a => (last_mean u T m a).symm)

lemma heat_eq (b : Covariant u T.Q W.M) :
    T.heat μ = transferMatrix u T.Q W.M 0 := by
  rw [← singleton_mean,Gate.heat,Gate.value,stripMean]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [Mask.empty,one_smul]
  change T.Q (fst a) * W.M (fst a) * (T.Q (fst a))ᴴ = _
  rw [← b.plain,entrance,strip,start]
  simp only [Matrix.mul_assoc]
  rfl

theorem closed_trace [DecidableEq I] (b : Covariant u T.Q W.M) (n : ℕ) :
    (∫ a, loop u m W a ∂periodic μ ν n) =
      shifted (transferMatrix u T.Q W.M) (n+1) m := by
  rw [← close_mean u T,mean_iterate,heat_eq u T b,trace_mul_comm,shifted,Nat.add_sub_cancel]

end Momentum

#print axioms Momentum.closing_cont
#print axioms Momentum.last_mean
#print axioms Momentum.close_mean
#print axioms Momentum.heat_eq
#print axioms Momentum.closed_trace

end FiveBox
end YMCS.Marked.FiniteLevel
