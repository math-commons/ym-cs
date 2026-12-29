import SeamSum
/-!
# Translate both members of the reflection form on the periodic lattice
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

open Torus.Rigid

def turn (cut : SiteCut.Cut N) (s : Date cut) : Test N →ₐ[ℝ] Test N :=
  ContinuousMap.compRightAlgHom ℝ ℝ
    ⟨Rigid.slide (shift cut s),continuous_pi fun _ => continuous_apply _⟩

lemma turn_value (cut : SiteCut.Cut N) (s : Date cut) (F : Test N) (U : Torus.Field N) :
    turn cut s F U = F (Rigid.slide (shift cut s) U) := rfl

lemma translated (cut : SiteCut.Cut N) (s : Date cut) (β : ℝ) (k : ℤ) (F : Test N) :
    probe β k 1 F = probe β k 1 (turn cut s F) := by
  rw [plain,plain]
  exact same_expectation (slide_law (shift cut s)) (fun U => density_slide _ U β k)
    _ (Complex.continuous_ofReal.comp F.continuous)

lemma move (cut : SiteCut.Cut N) (s t : Date cut) (x : Site N) :
    addr (shift cut s) (placeAt cut t x) = placeAt cut (t+s) x := by
  change placeAt cut t x + shift cut s = _
  funext i
  by_cases h : i = cut.axis
  · subst i
    simp [placeAt,shift]
    abel
  simp [placeAt,shift,h]

lemma back (cut : SiteCut.Cut N) (s t : Date cut) (x : Site N) (b : Bool) :
    addr (shift cut s) (cut.foot b (placeAt cut t x)) =
      cut.foot b (placeAt cut (t-s) x) := by
  change cut.foot b (placeAt cut t x) + shift cut s = _
  funext i
  by_cases h : i = cut.axis
  · subst i
    cases b <;> simp [SiteCut.Cut.foot,SiteCut.Cut.image_same,placeAt,Torus.step,shift] <;> abel
  cases b <;> simp [SiteCut.Cut.foot,cut.image_ne _ h,placeAt,Torus.step,shift,h]

lemma forward (cut : SiteCut.Cut N) (s t : Date cut) (β : ℝ) (k : ℤ) :
    turn cut s (slice cut β k t) = slice cut β k (t+s) := by
  ext U
  rw [turn_value,slice_value,slice_value,strip_value,strip_value]
  simp only [SiteCut.mark,↓reduceIte,face_slide,move]

lemma backward (cut : SiteCut.Cut N) (s t : Date cut) (β : ℝ) (k : ℤ) :
    turn cut s (mirror cut (slice cut β k t)) = mirror cut (slice cut β k (t-s)) := by
  ext U
  rw [turn_value,mirror_apply,mirror_apply,slice_value,slice_value,strip_value,strip_value]
  simp only [cut.mark_mirror]
  simp only [SiteCut.Cut.reflectMark,SiteCut.mark,↓reduceIte,face_slide,back]

#print axioms translated
#print axioms move
#print axioms back
#print axioms forward
#print axioms backward

end Seam

end YMCS.Marked.FiniteLevel.Flow
