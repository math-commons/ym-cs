import BeamBend
import BeamArcs
/-!
# Extrapolation of three finite samples for pointwise limits of tables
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

def slot (n j : ℕ) : Aux.T n := ⟨min n j,Nat.lt_succ_of_le (min_le_left _ _)⟩

def Tables (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (W : ℕ → Table n) (c : ℝ), 0 ≤ c ∧
    ∀ j ≤ n, Tendsto (fun i => c * (W i).sum j) atTop (𝓝 (f j))

lemma through_bend {f : ℕ → ℝ} {F : ℕ → ℕ → ℝ}
    (g : ∀ b ≤ n, Tendsto (fun i => F i b) atTop (𝓝 (f b)))
    (w : (j+2)*d ≤ n) :
    Tendsto (fun i => bend (F i) d j) atTop (𝓝 (bend f d j)) :=
  ((g (j*d) ((Nat.mul_le_mul_right d (by omega : j ≤ j+2)).trans w)).sub
    ((g ((j+1)*d) ((Nat.mul_le_mul_right d (by omega : j+1 ≤ j+2)).trans w)).const_mul 2)).add
      (g _ w)

theorem Tables.split {f : ℕ → ℝ} (g : Tables n f) (q : 0 ≤ r) (w : j ≤ m)
    (h : (m+2)*d ≤ n) :
    r^(m-j)*bend f d j ≤ r^m*bend f d 0 + bend f d m := by
  obtain ⟨W,c,l,y⟩ := g
  have u (i : ℕ) (a : i ≤ m) : (i+2)*d ≤ n :=
    (Nat.mul_le_mul_right d (by omega : i+2 ≤ m+2)).trans h
  have v := fun k (a : k ≤ m) => through_bend
    (F:=fun i j => c * (W i).sum j) y (u k a)
  refine le_of_tendsto_of_tendsto ((v j w).const_mul _)
    (((v 0 (Nat.zero_le _)).const_mul _).add (v m le_rfl)) (Eventually.of_forall fun i => ?_)
  have e := mul_le_mul_of_nonneg_left (((W i).diff d).split q w
    (show m*d ≤ n-2*d from by rw [Nat.add_mul] at h; omega)) l
  rw [Table.sum_diff _ (u j w),← Nat.zero_mul d,Table.sum_diff _ (u 0 (Nat.zero_le _)),
    Table.sum_diff _ h] at e
  unfold bend at *
  linarith only [e]

#print axioms Tables.split

end Beam
end YMCS.Torus.WilsonLoop.Time
