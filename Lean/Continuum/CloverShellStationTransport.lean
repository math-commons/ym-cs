import CloverShellStationPrice
/-! Centered signed transport on the torus. Both the length and the signed counts use the shortest coordinate lifts. -/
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
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}
open YMCS.Ward.Path (offset close changes unchanged)
variable {o x y : Site M} {i : Axis}

def shortWord (o x : Site M) := ordered (fun j => (offset o x j).toNat)
  (fun j => (-offset o x j).toNat)

lemma short_length (o x : Site M) :
    (shortWord o x).length = (offset o x 0).natAbs + (offset o x 1).natAbs +
      (offset o x 2).natAbs := by
  simp only [shortWord,ordered,axisWord,List.length_append,List.length_replicate]
  omega

lemma short_net (o x : Site M) (i : Axis) :
    ((shortWord o x).count (i,false) : ℤ) - (shortWord o x).count (i,true) = offset o x i := by
  fin_cases i <;> simp [shortWord,ordered,axisWord,List.count_replicate] <;> omega

lemma short_end (V : Field M) (o x : Site M) :
    (links V).endAt o (shortWord o x) = x := by
  change o + YMCS.TreeQuotient.offset (d M) (shortWord o x) = x
  rw [shortWord,ordered_offset]
  funext i
  rw [Pi.add_apply,Finset.sum_apply,sum_eq_single i]
  · have a : (((offset o x i).toNat:ℤ) - ((-offset o x i).toNat:ℤ)) = offset o x i := by omega
    have b := congrArg (fun t : ℤ => (t : ZMod (M i).val)) a
    simp only [Int.cast_sub,Int.cast_natCast] at b
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,d,Pi.single_eq_same,mul_one]
    rw [b]
    simp [YMCS.Ward.Path.offset]
  · intro j _ h
    simp [d,Pi.single_eq_of_ne (Ne.symm h)]
  · simp

end
end YMCS.Torus.Vacuum.Forest
