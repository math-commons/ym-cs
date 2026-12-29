import LoopTimeTileVanishing
import LoopTimeMaximum
/-!
# A convex autocorrelation estimate for an arbitrary continuous plane test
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable (β : ℝ) (l : ℕ) (F : Plane.Links N → ℂ)

def lag (n : ℕ) := (expectation β l (fun U : Field N =>
  conj (F (slice 0 U)) * F (slice n U))).re

variable {F} {β} (d : EvenBox N) (b : 1 ≤ β) (a : Continuous F)

include a in
lemma lag_shift (i j : ℕ) :
    (expectation β l (fun U => conj (F (slice (-(j:Stamp N)) U)) * F (slice i U))).re =
      lag β l F (i+j) := by
  rw [← stationary β l (j:Stamp N) (F:=fun U => conj (F (slice (-(j:Stamp N)) U)) * F (slice i U))
    ((Complex.continuous_conj.comp (a.comp (slice_cont (-(j:Stamp N))))).mul
      (a.comp (slice_cont (i:Stamp N))))]
  simp only [slice_shift,neg_add_cancel,Nat.cast_add,lag]

include d b a in
lemma lag_pair (i j : ℕ) (hi : i+i ≤ (N 2).val) (hj : j+j ≤ (N 2).val) :
    2 * lag β l F (i+j) ≤ lag β l F (i+i) + lag β l F (j+j) := by
  obtain ⟨n,e⟩ := d 2
  let K := ![i,j]
  let f (x : Fin 2) (U : Field N) := F (slice (K x) U)
  have y (x : Fin 2) : K x + K x ≤ (N 2).val := by fin_cases x;exact hi;exact hj
  have z (x : Fin 2) : Early (N:=N) (K x) := by
    unfold Early
    rw [ZMod.val_natCast_of_lt (by have := y x;have := (N 2).pos;omega)]
    exact y x
  have p := Bar.plain (l:=l) (origin e) d b f (fun _ => a.comp (slice_cont _))
    (fun x X U V => congrArg F (slice_near e _ (z x) X U V))
  have h := InfiniteBox.two_scalars _ p 1 1
  simp only [f,slice_mirror,lag_shift l a,K,Matrix.cons_val_zero,
    Matrix.cons_val_one,add_comm j i] at h
  linarith only [h]


include d b a in
theorem lag_one : lag β l F 1 ≤ lag β l F 0 := by
  obtain ⟨n,e⟩ := d 2
  let h := (origin e).width
  have m : (N 2).val = h+h := (origin e).period_width
  have u : 1 ≤ h := by have := (N 2).pos;omega
  have v : lag β l F (h+h) ≤ lag β l F 0 := by
    rw [← m]
    simp [lag]
  have z := midpoint_maximum (fun i => lag β l F (i+i)) (B:=lag β l F 0)
    (n:=h) le_rfl v (fun k p => by
      have q := lag_pair l d b a k (k+2) (by omega) (by omega)
      rw [show k+1+(k+1) = k+(k+2) by omega]
      exact q) 1 u
  have t := lag_pair l d b a 0 1 (by omega) (by omega)
  norm_num at z t
  linarith only [t,z]

end Tile

#print axioms Tile.lag_shift
#print axioms Tile.lag_pair
#print axioms Tile.lag_one

end YMCS.Torus.WilsonLoop.Time
