import LoopStepTelescoping
/-!
# Two consequences of even-index rectangle concavity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Band

def Bends (d : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ N →
  ((j:ℝ)-i)*(d k-d j) ≤ ((k:ℝ)-j)*(d j-d i)

variable {d : ℕ → ℝ} {N i j k : ℕ} {V : ℝ}

lemma Bends.terminal (h : Bends d N) (a : i ≤ j) (b : j ≤ k) (t : k ≤ N)
    (p : 0 ≤ V) (u : d k-d i ≤ V) : d k-d j ≤ V := by
  by_cases z : d j < d i
  · have g := h i j k a b t
    have r : i < j := lt_of_le_of_ne a (fun e => z.ne (congrArg d e.symm))
    have s : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast r)
    have m : (0:ℝ) ≤ (k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast b)
    exact (nonpos_of_mul_nonpos_right
      (g.trans (mul_nonpos_of_nonneg_of_nonpos m (sub_nonpos.mpr z.le))) s).trans p
  linarith

lemma Bends.adjacent (h : Bends d N) (a : i < j) (b : j ≤ k) (t : k ≤ N)
    (x : k-j ≤ 2*(j-i)) (p : 0 ≤ V) (u : d j-d i ≤ V) :
    d k - d j ≤ 2*V := by
  have g := h i j k a.le b t
  have q : (0:ℝ) ≤ (k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast b)
  have v : (k:ℝ)-j ≤ 2*((j:ℝ)-i) := by
    have y := (Nat.cast_le (α:=ℝ)).mpr x
    rwa [Nat.cast_sub b,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub a.le] at y
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)-i from sub_pos.mpr (by exact_mod_cast a))
  exact g.trans <| (mul_le_mul_of_nonneg_left u q).trans
    ((mul_le_mul_of_nonneg_right v p).trans_eq (by ring))

end Band

end Step

#print axioms Step.Band.Bends.terminal
#print axioms Step.Band.Bends.adjacent

end YMCS.Torus.WilsonLoop.Time
