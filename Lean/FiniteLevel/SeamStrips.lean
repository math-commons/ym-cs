import SeamMeans
/-!
# Open strips with a translated entry
Move the entrance of the first slice. The interior bonds and the
other end of the strip use the ordinary Wilson gate.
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

def start (a : Patch X G n) :=
  core W a * u.spin m * (T.Q (u.shift (-m) (fst a)))ᴴ

def strip (a : Patch X G n) := T.Q (lst a) * start u T m a

def stripMean (n : ℕ) := ∫ a, strip u T m a ∂base μ ν n

def stitch (a : Patch X G n) (b : Patch X G k) (g : G) :=
  (T.Q (lst b) * core W b) * W.P (fst b) (lst a) g * start u T m a

lemma start_cont : Continuous (start u T m (n:=n)) :=
  ((core_cont W).matrix_mul continuous_const).matrix_mul
    (T.cont.comp ((u.cont (-m)).comp ((continuous_apply _).comp continuous_fst))).matrix_conjTranspose

lemma strip_cont : Continuous (strip u T m (n:=n)) :=
  (T.cont.comp ((continuous_apply _).comp continuous_fst)).matrix_mul (start_cont u T m)

lemma stitch_cont : Continuous (fun z : (Patch X G n × Patch X G k) × G =>
    stitch u T m z.1.1 z.1.2 z.2) := by
  have h := T.cont
  have p := W.p
  have c := core_cont (n:=k) W
  have d := start_cont u T m (n:=n)
  unfold stitch fst lst
  fun_prop

lemma stitch_formula {d : ℕ} (e : d = n+1+k) (a : Patch X G d) :
    strip u T m a = stitch u T m (left e a) (right e a) (link e a) := by
  rw [strip,start,splice W e,(borders e a).1,(borders e a).2]
  simp only [stitch,start,Matrix.mul_assoc]

lemma stitch_average [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure ν]
    (a : Patch X G n) (b : Patch X G k) :
    (∫ g, stitch u T m a b g ∂ν) = T.sealed b * strip u T m a := by
  have c : Continuous (W.P (fst b) (lst a)) := W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  unfold stitch
  rw [mean_sandwich (c.integrable_of_hasCompactSupport (.of_compactSpace _)),T.bond_mean]
  simp only [Gate.sealed,strip,Matrix.mul_assoc]

end Momentum

#print axioms Momentum.start_cont
#print axioms Momentum.strip_cont
#print axioms Momentum.stitch_cont
#print axioms Momentum.stitch_formula
#print axioms Momentum.stitch_average

end FiveBox
end YMCS.Marked.FiniteLevel
