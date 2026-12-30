import WOffsetMirror
/-! Checking every positive-link origin, including the upper transverse edge. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Tile
variable {j : Axis} {R h : ℤ}

lemma width_run {U V : Field N}
    (p : ∀ x : Site N, ∀ j, R ≤ ((x 2).val:ℤ) →
      ((x 2).val:ℤ) ≤ r-R-1 → U (x,j) = V (x,j))
    (x : Site N) (hv : x 2 = (h : Stamp N))
    (e : XJ.Cut N r) (z : 0 ≤ R) (lo : R ≤ h) (hi : h + (a:ℤ) ≤ r-R-1) :
    run 2 U x a = run 2 V x a := by
  induction a generalizing x h with
  | zero => rfl
  | succ a ih =>
    have u : (N 2).val = r+1+r+1 := e
    have v : ((x 2).val:ℤ) = h := by
      rw [hv,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
    have w : Torus.step x 2 2 = ((h+1:ℤ):Stamp N) := by simp [Torus.step,hv]
    rw [Tile.succ,Tile.succ,p x 2 (by omega) (by omega),ih _ w (by omega) (by omega)]

lemma transverse_run {U V : Field N}
    (p : ∀ x : Site N, ∀ j, R ≤ ((x 2).val:ℤ) →
      ((x 2).val:ℤ) ≤ r-R-1 → U (x,j) = V (x,j))
    (x : Site N) (hv : x 2 = (h : Stamp N))
    (e : XJ.Cut N r) (pj : j ≠ 2) (z : 0 ≤ R) (lo : R ≤ h) (hi : h ≤ r-R-1) :
    run j U x a = run j V x a := by
  refine Tile.run_trans pj _ _ x ?_ _
  intro y i b _
  have u : (N 2).val = r+1+r+1 := e
  have v : ((y 2).val:ℤ) = h := by
    rw [b,hv,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
  exact p y i (by omega) (by omega)

lemma at_top (x : Site N) (hv : x 2 = (h : Stamp N)) (a : ℕ) :
    reach 2 x a 2 = ((h+a:ℤ):Stamp N) := by
  simp [reach,hv,nsmul_eq_mul]

lemma square_slab (x : Site N) (hv : x 2 = (h : Stamp N))
    (e : XJ.Cut N r) (pj : j ≠ 2) (z : 0 ≤ R) (lo : R ≤ h) (hi : h + (a:ℤ) ≤ r-R-1) :
    Slab R (r-R-1) (rectangle x 2 j a a).value := by
  intro U V p
  have q := fun y i => p (y,i)
  rw [Contour.value,Contour.value,Tile.rect,Tile.rect,
    width_run q x hv e z lo hi,
    width_run q _ ((other pj x a).trans hv) e z lo hi,
    transverse_run q _ (at_top x hv a) e pj z (by omega) hi,
    transverse_run q x hv e pj z lo (by omega)]

#print axioms square_slab

end YMCS.Torus.WilsonLoop.Time.Separation
