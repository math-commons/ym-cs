import BeamSlope
/-!
# The four-sample ratio test applies to the untruncated signed integrals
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n m d j : ℕ} {r K : ℝ}

theorem Tables.ratio {f : ℕ → ℝ} (g : Tables n f) (r : ℝ) (w : (j+4)*d ≤ n) :
    r*slope (bend f d) r j ≤ slope (bend f d) r (j+1) := by
  obtain ⟨W,c,l,y⟩ := g
  have u (i : ℕ) (a : i ≤ j+2) : (i+2)*d ≤ n :=
    (Nat.mul_le_mul_right d (by omega : i+2 ≤ j+4)).trans w
  have v := fun k (a : k ≤ j+2) => through_bend
    (F:=fun i j => c * (W i).sum j) y (u k a)
  have e (k : ℕ) (a : k ≤ j+1) :
      Tendsto (fun i => slope (bend (fun t => c*(W i).sum t) d) r k)
        atTop (𝓝 (slope (bend f d) r k)) :=
    (v (k+1) (by omega)).sub ((v k (by omega)).const_mul r)
  refine le_of_tendsto_of_tendsto ((e j (by omega)).const_mul _)
    (e _ le_rfl) (Eventually.of_forall fun i => ?_)
  have b := mul_le_mul_of_nonneg_left ((W i).bend_ratio r w) l
  unfold slope bend at *
  linarith only [b]

lemma propagate {D : ℕ → ℝ} (q : 0 < r) (b : slope D r m ≤ 0)
    (v : ∀ i < m, r*slope D r i ≤ slope D r (i+1)) :
    ∀ i ≤ m, slope D r i ≤ 0 := by
  intro i h
  induction h using Nat.decreasingInduction with
  | self => exact b
  | of_succ i h ih =>
    exact nonpos_of_mul_nonpos_right ((v i h).trans ih) q

theorem Channel.ratio (C : Channel n) (q : 0 < r)
    (w : (m+3)*d ≤ n) (b : bend C.curve d (m+1) ≤ r*bend C.curve d m) :
    bend C.curve d m ≤ 24*r^m := by
  let D := bend C.curve d
  have e : ∀ i ≤ m, slope D r i ≤ 0 :=
    propagate q (sub_nonpos.mpr b) (fun i p => C.tables.ratio r
      ((Nat.mul_le_mul_right _ (by omega : i+4 ≤ m+3)).trans w))
  suffices h : ∀ i ≤ m, D i ≤ 24*r^i from h _ le_rfl
  intro i l
  induction i with
  | zero => simpa using C.bend_start d
  | succ i ih =>
    calc
      _ ≤ r*D i := sub_nonpos.mp (e i (by omega))
      _ ≤ r*(24*r^i) := mul_le_mul_of_nonneg_left (ih (by omega)) q.le
      _ = _ := by rw [pow_succ]; ring

#print axioms Tables.ratio
#print axioms propagate
#print axioms Channel.ratio

end Beam
end YMCS.Torus.WilsonLoop.Time
