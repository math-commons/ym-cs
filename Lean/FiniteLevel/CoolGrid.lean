import PinCeiling
/-!
# Dyadic cooling on the same spatial square changes the aspect ratio by an integer factor
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m r M : ℕ} {C : ℝ} {P : Period → ℝ}
def stretch (M n : ℕ) := (M:ℝ) * aspect n

lemma stretch_pos (p : 0 < M) (n : ℕ) : 0 < stretch M n :=
  mul_pos (Nat.cast_pos.mpr p) (aspect_pos n)

lemma stretch_zero (p : 0 < M) : Tendsto (stretch M) atTop (𝓝[>] 0) := by
  have t := (tendsto_nhdsWithin_iff.mp aspect_zero).1.const_mul (M:ℝ)
  rw [mul_zero] at t
  exact tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall (stretch_pos p)⟩

lemma stretched (B : Schedule) (p : 0 < M) (n : ℕ) :
    (2:ℝ) / stretch M n * (stretch M n * scale B n) = (CapSignal.width n:ℝ) * B.R := by
  rw [← CapSignal.across B n]
  have a := stretch_pos p n
  have b := aspect_pos n
  field_simp

theorem long_limit (B : Schedule) (p : 0 < M) (n : ℕ) :
    Tendsto (fun j => B.mesh j (panel n M)) atTop (Thin.meshes B.R (scale B n) (stretch M n)) := by
  apply tendsto_comap_iff.mpr
  have h (j : ℕ) : lengths (B.mesh j (panel n M)) =
      ObservationGrid.cell (stretch M n * scale B n)
        ((2:ℝ) / stretch M n * (stretch M n * scale B n))
        ((2:ℝ) / stretch M n * (stretch M n * scale B n)) := by
    rw [stretched B p n,stretch,mul_assoc,CapSignal.times]
    have v : 0 < CapSignal.width n := by unfold CapSignal.width; omega
    funext i
    fin_cases i
    · exact B.side_length j v
    · exact B.side_length j v
    · exact B.side_length j p
  have w := tendsto_const_nhds (x:=ObservationGrid.cell (stretch M n * scale B n)
    ((2:ℝ) / stretch M n * (stretch M n * scale B n))
    ((2:ℝ) / stretch M n * (stretch M n * scale B n))) (f:=atTop (α:=ℕ))
  exact B.spacing_zero.prodMk_nhds (w.congr' (Eventually.of_forall fun j => (h j).symm))

theorem long_copy (B : Schedule) (p : 0 < M) (n j : ℕ) :
    replicateSides (timeCopies ⟨2,by decide⟩) (B.mesh j (panel n M)) =
      B.mesh j (panel n (2*M)) := by
  have h : (replicateSides (timeCopies ⟨2,by decide⟩) (B.mesh j (panel n M))).sides =
      (B.mesh j (panel n (2*M))).sides := by
    funext i
    apply Subtype.ext
    fin_cases i
    · exact one_mul (B.side j (CapSignal.width n)).val
    · exact one_mul (B.side j (CapSignal.width n)).val
    · change 2 * (B.side j M).val = (B.side j (2*M)).val
      rw [Schedule.side_exact _ _ p,Schedule.side_exact _ _ (mul_pos two_pos p),mul_assoc]
  exact Mesh.mk.injEq .. |>.mpr ⟨rfl,h,rfl⟩

#print axioms stretch_pos
#print axioms stretch_zero
#print axioms stretched
#print axioms long_limit
#print axioms long_copy

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
