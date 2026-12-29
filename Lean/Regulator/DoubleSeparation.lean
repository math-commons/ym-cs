import DoubleModes
import HeatGeometry
import HighGrid
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

open YMCS.Ward.Path

lemma Double.site_distance (a : Double M N) (h : Tall m M) (y z : Site N)
    (r : a.project y = a.project z) (p : y ≠ z) :
    (m:ℝ) ≤ dist (locate y) (locate z) := by
  by_contra! i
  cases m with
  | zero => exact (not_lt_of_ge dist_nonneg) (by simpa using i)
  | succ m =>
    let w := YMCS.Ward.Path.offset z y
    have e : atOffset z w = y := by
      funext j
      simp [atOffset,w,YMCS.Ward.Path.offset]
    have s : Short m w := by
      intro j
      have u : ((w j).natAbs:ℝ) < ((m+1:ℕ):ℝ) := lt_of_le_of_lt
        ((actualGrid N).2 z y j) i
      have v : (w j).natAbs < m+1 := by exact_mod_cast u
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.le_of_lt_succ v
    have k := (no_winding (a.project z) h s).mp (by rw [← a.moves,e,r])
    exact p (e.symm.trans (by rw [k,at_zero]))

lemma Double.far (a : Double M N) (h : Tall m M) (i j : Slice.Free l N)
    (r : a.slot i = a.slot j) (p : i ≠ j) :
    (m:ℝ) ≤ dist (anchor l N i) (anchor l N j) := by
  have w := congrArg Subtype.val r
  have e : i.val.1 ≠ j.val.1 := fun u => p (Subtype.ext
    (Prod.ext u (show i.val.2 = j.val.2 from Prod.mk.inj w |>.2)))
  have q : Tall (l.val*m) (fine l M) := fun k => Nat.mul_le_mul_left _ (h k)
  have d := (a.finer l).site_distance q _ _ (Prod.mk.inj w).1 e
  rw [anchor,anchor,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div,
    ← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  rwa [Nat.cast_mul] at d

def Double.geometry (a : Double M N) (l : ℕ+) (h : Tall m M) :
    YMCS.Conditioning.Cover (Slice.Free l N) (Slice.Free l M) m where
  d i j := dist (anchor l N i) (anchor l N j)
  proj := a.slot
  pos _ _ := dist_nonneg
  tri _ _ _ := dist_triangle _ _ _
  sym _ _ := dist_comm _ _
  sep := a.far h

end Repeated

end
end YMCS.Torus.Vacuum.Forest
