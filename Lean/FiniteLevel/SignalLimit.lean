import SignalSamples
/-!
# The two regularized measurements converge to precisely the two existing excitation readings
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut
variable {l n : ℕ} {d : ℝ} {c : Free.Span}

def tracks {s : ℕ} (X : Samples s) (O : ℕ → Observation 1 s) :=
  (∀ j, MomentCap.even (O j)) ∧ Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X))

def octetCost (l : ℕ) (d : ℝ) (o : Observation 1 slots) :=
  √(√‖MomentCap.measured (l:ℤ) 8 (octetLabels d) o‖)

def pairValue (l : ℕ) (d : ℝ) (o : Observation 1 2) :=
  ‖InfiniteBox.sign (probe01 d) * MomentCap.measured (l:ℤ) 8 (reflected d).labels o‖

lemma octet_limit (l : ℕ) {O : ℕ → Observation 1 slots} (u : 0 < d) (w : d < c.size/2)
    (g : tracks (octetPoints d c) O) :
    Tendsto (octetCost l d ∘ O) atTop (𝓝 (Eight.source l c (probe01 d))) := by
  have t := MomentCap.continuum one_pos (l:ℤ) eight.le (octetLabels d)
    (octet_ok u w) (Eventually.of_forall g.1) g.2
  exact t.norm.sqrt.sqrt

lemma pair_limit (l : ℕ) {O : ℕ → Observation 1 2} (u : 0 < d) (w : d < c.size/2)
    (b : c.size/2 < (2*n:ℕ)/(3:ℝ)) (g : tracks (pairPoints d n) O) :
    Tendsto (pairValue l d ∘ O) atTop (𝓝 (pairView l (probe01 d) (2*n))) := by
  have t := MomentCap.continuum one_pos (l:ℤ) (by decide : 2 ≤ 8)
    (reflected d).labels (pair_ok u w b) (Eventually.of_forall g.1) g.2
  exact (t.const_mul (InfiniteBox.sign (probe01 d))).norm

lemma eventual_large (c : Free.Span) : ∀ᶠ n : ℕ in atTop, c.size/2 < (2*n:ℕ)/(3:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (3*c.size))] with n h
  push_cast
  linarith [c.pos]

end CapSignal

#print axioms CapSignal.octet_limit
#print axioms CapSignal.pair_limit
#print axioms CapSignal.eventual_large

end FiveBox
end YMCS.Marked.FiniteLevel
