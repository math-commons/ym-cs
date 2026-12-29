import SignedFiveOutside
/-! A clover centered anywhere inside the fine patch of the predicted outgoing face. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}

lemma RoomAt.tile {z y : Site N} (h : RoomAt z R 3 y) (a : Site N)
    (b : ∀ d, (a d).val < 7) (d : Axis) :
    (addr z (addr (y-pivot N) a) d).val < 2*R+1 := by
  obtain ⟨c,g,j,e⟩ := h d
  have t : a d + (y d - 3) + z d = (((a d).val + (c-3):ℕ) : ZMod (N d).val) := by
    rw [Nat.cast_add,Nat.cast_sub g,Nat.cast_ofNat,ZMod.natCast_zmod_val,← e]
    abel
  change (a d + (y d - 3) + z d).val < _
  rw [t,ZMod.val_natCast]
  have := b d
  exact (Nat.mod_le _ _).trans_lt (by omega)

lemma RoomAt.mark {z y : Site N} (h : RoomAt z R 3 y) (b : Wide N) (g : 0 < β)
    (p : Label) :
    Box (2*R+1) (fun U => Y β (slide z U) y p / (β:ℂ)) := by
  refine ⟨(((Y_continuous β y p).measurable.comp (slide_law z).measurable).div_const _),
    fun U => ?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg g.le,div_le_one g]
    exact Y_bound g.le _ _ _
  intro U V e
  have f : addr (y-pivot N) (pivot N) = y := by
    change pivot N+(y-pivot N) = y
    abel
  have u := (palm_box b g p).localize (slide (y-pivot N) (slide z U))
    (slide (y-pivot N) (slide z V)) (fun a i t => e _ i (h.tile a t))
  simpa only [palm,Y_slide,f] using u

end YMCS.Marked.Shell.LocalPhase
end
