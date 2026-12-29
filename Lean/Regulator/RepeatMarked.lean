import RepeatTree
import RepeatKernel
import DisplacedSlice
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

lemma tree_indicator (x : Site (fine l M)) (i : Axis) :
    marked l M (x,i) ↔ ∃ p : ¬Root l M (Torus.step x i),
      last (l := l) (M := M) ⟨Torus.step x i,p⟩ = i := by
  constructor
  · rintro ⟨z,w⟩
    have u : step x i = z.val := by
      have t : step (incoming z).1 (incoming z).2 = z.val := arrive z
      rw [w] at t
      exact t
    have a : ¬Root l M (step x i) := by rw [u]; exact z.property
    refine ⟨a,?_⟩
    rw [show (⟨step x i,a⟩ : Slice.Node l M) = z from Subtype.ext u]
    exact (Prod.mk.inj w).2
  · rintro ⟨p,w⟩
    refine ⟨⟨Torus.step x i,p⟩,?_⟩
    rw [incoming,prev,w]
    exact Prod.ext (add_sub_cancel_right _ _) rfl

lemma Double.residue (a : Double M N) (y : Site (fine l N)) :
    Schur.Estimate.residue l M ((a.finer l).project y) = Schur.Estimate.residue l N y := by
  funext i
  apply Fin.ext
  simp only [Schur.Estimate.residue,Double.project,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

lemma Double.marked (a : Double M N) (y : Site (fine l N)) (i : Axis) :
    Slice.marked l M ((a.finer l).project y,i) ↔ Slice.marked l N (y,i) := by
  rw [tree_indicator,tree_indicator,← Double.step]
  simp only [Root,last,a.residue]

def Double.slot (a : Double M N) (j : Slice.Free l N) : Slice.Free l M :=
  ⟨((a.finer l).project j.val.1,j.val.2),fun w => j.property ((a.marked _ _).mp w)⟩

theorem Double.displace (a : Double M N) (U : Field (fine l M)) (v : Modes l M) :
    Slice.displace l N ((a.finer l).copy U) (v ∘ a.slot) =
      (a.finer l).copy (Slice.displace l M U v) := by
  funext i
  rcases i with ⟨x,j⟩
  by_cases e : Slice.marked l N (x,j)
  · simp only [Slice.displace,Double.copy,dif_pos e,dif_pos ((a.marked _ _).mpr e)]
  · have q := mt (a.marked x j).mp e
    simp only [Slice.displace,Double.copy,dif_neg e,dif_neg q]
    rfl

end Repeated

end
end YMCS.Torus.Vacuum.Forest
