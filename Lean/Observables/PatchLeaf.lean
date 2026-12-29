import PatchFace

/-!
# Compare the four transported leaves at a common base point
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}


def backAt (x : Points G) (i : Axis) (s : Bool) : Points G :=
  fun a => Torus.back (x a) i s

def guide (P : Fields R G) (x : Points G) (i : Axis) (s : Bool) : Spins R :=
  fun a U => Torus.path (P a U) (x a) i s

def petal (P : Fields R G) (x : Points G) (i j : Axis) (s t : Bool) : Spins R :=
  fun a U => Torus.leaf (P a U) (x a) i j s t

lemma Beside.backAt (h : Beside x y) (i : Axis) (s : Bool) :
    Beside x (LocalLift.backAt y i s) := by
  cases s
  · exact h
  have e : LocalLift.backAt y i true = LocalLift.hop y (i,true) := by
    funext a
    simp [LocalLift.backAt,Torus.back,sub_eq_add_neg,LocalLift.hop,TreeQuotient.signed,Prediction.d]
  rw [e]
  exact h.hop (i,true)

lemma SmoothPatch.guide (u : SmoothPatch x P) (h : Beside x y) (i : Axis) (s : Bool) :
    CloseToOne R 2 (LocalLift.guide P y i s) := by
  cases s
  · exact close_one R 2
  exact (u.link _ (h.backAt i true) i).inv

theorem SmoothPatch.petal (u : SmoothPatch x P) (i j : Axis) (s t : Bool) :
    Agrees R 5 (LocalLift.petal P x i j s t) (oneLoop P x i j) := by
  have a := same_site x
  have h := a.backAt j t
  have z := (u.guide a j t).mul (u.guide h i s)
  have r := u.change _ (h.backAt i s) i j
  have e := (u.size i j).same r (by decide)
  exact ((expand_left z e).weaken (by decide : 5 ≤ 2+4)).trans r

def sine (U : Spins R) : Blocks R := embed R U - embed R U⁻¹

lemma Agrees.sine (h : Agrees R n U V) :
    Fast R n (LocalLift.sine U - LocalLift.sine V) := by
  have f : Fast R n (embed R U - embed R V) := h
  have g : Fast R n (embed R U⁻¹ - embed R V⁻¹) := h.inv
  unfold LocalLift.sine
  convert f.sub g using 1
  abel

lemma CloseToOne.sine (h : CloseToOne R n U) : Fast R n (LocalLift.sine U) := by
  simpa only [LocalLift.sine,sub_sub_sub_cancel_right] using h.at.sub h.inv.at

lemma CloseToOne.sine_pow (h : CloseToOne R n U) (m : ℕ) :
    Fast R (n+n) (LocalLift.sine (U^m) - (m:ℂ) • LocalLift.sine U) := by
  have g := h.inv.expand m
  rw [inv_pow] at g
  unfold LocalLift.sine
  convert (h.expand m).sub g using 1
  simp only [smul_sub]
  abel

#print axioms Beside.backAt
#print axioms SmoothPatch.guide
#print axioms SmoothPatch.petal
#print axioms Agrees.sine
#print axioms CloseToOne.sine
#print axioms CloseToOne.sine_pow

end YMCS.Marked.XJ.Match.Compatible.LocalLift
