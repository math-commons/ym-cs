import SeamProbe
/-!
# Opposite-wall tests and the two real vectors in the reflected form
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

def OnWall (cut : SiteCut.Cut N) (Y : Probe N) :=
  (∀ B, ‖Y B‖ ≤ 1) ∧ ∀ B U V, Y (cut.paste B U V) = Y B

def Left (cut : SiteCut.Cut N) (F : Test N) :=
  ∀ B U V, F (cut.paste B U V) = F (cut.paste B U U)

def block (cut : SiteCut.Cut N) (β : ℝ) (F : Test N) (B U : Torus.Field N) : ℂ :=
  ↑(cut.halfWeight true (boltzmann β) (fun _ => true) B U * F (cut.paste B U U))

lemma block_cont (cut : SiteCut.Cut N) (β : ℝ) (F : Test N) (B : Torus.Field N) :
    Continuous (block cut β F B) :=
  Complex.continuous_ofReal.comp ((cut.half_cont true (bcont β) _ B).mul
    (F.continuous.comp (cut.paste_cont continuous_const continuous_id continuous_id)))

lemma seam_nn (cut : SiteCut.Cut N) (β : ℝ) (B : Torus.Field N) : 0 ≤ cut.seamWeight β B :=
  cut.boundary_nn true (fun _ => (Real.exp_pos _).le) _ _

lemma wall_one (cut : SiteCut.Cut N) : OnWall cut 1 := ⟨by simp,by simp⟩

lemma left_one (cut : SiteCut.Cut N) : Left cut 1 := fun _ _ _ => rfl

lemma factor (a : Left cut F) (b : Left cut G) (y : OnWall cut Y)
    (β : ℝ) (B U V : Torus.Field N) :
    (Torus.gauge β (cut.paste B U V):ℂ) *
      (Y (cut.paste B U V) * ↑((F * mirror cut G) (cut.paste B U V))) =
    (↑(cut.seamWeight β B) * Y B) *
      (block cut β F B U * conj (block cut β G B V)) := by
  rw [ContinuousMap.mul_apply,mirror_apply,cut.paste_swap,a B U V,b B V U,
    y.2,gauge_product,cut.split_weight]
  change (↑(cut.seamWeight β B * (cut.halfWeight true (boltzmann β) (fun _ => true) B U *
    cut.halfWeight true (boltzmann β) (fun _ => true) B V)):ℂ) * _ = _
  simp only [block,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

#print axioms block_cont
#print axioms left_one
#print axioms factor

end Seam

end YMCS.Marked.FiniteLevel.Flow
