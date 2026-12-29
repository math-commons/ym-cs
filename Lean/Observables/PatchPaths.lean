import PatchSquare

/-!
# Parallel transport along signed words near the marked site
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


def arrive (x : Points G) (s : List Dir) : Points G :=
  fun a => x a + TreeQuotient.offset (Prediction.d (G a)) s

def route (P : Fields R G) (x : Points G) (s : List Dir) : Spins R :=
  fun a U => (links (P a U)).along (x a) s

lemma arrive_empty (x : Points G) : arrive x [] = x := by
  funext a
  simp [arrive,TreeQuotient.offset]

lemma arrive_next (x : Points G) (b : Dir) (s : List Dir) :
    arrive x (b::s) = arrive (hop x b) s := by
  funext a
  simp [arrive,TreeQuotient.offset,hop,add_assoc]

lemma arrive_swap (x : Points G) (b : Dir) (s : List Dir) :
    arrive (hop x b) s = hop (arrive x s) b := by
  funext a
  exact add_right_comm _ _ _

lemma arrive_both (x : Points G) (s t : List Dir) :
    arrive (arrive x s) t = arrive (arrive x t) s := by
  funext a
  exact add_right_comm _ _ _

lemma Beside.arrive (h : Beside x y) (s : List Dir) : Beside x (LocalLift.arrive y s) := by
  induction s generalizing y with
  | nil => rwa [arrive_empty]
  | cons b w ih => rw [arrive_next]; exact ih (h.hop b)

lemma route_empty (P : Fields R G) (x : Points G) : route P x [] = 1 := rfl

lemma route_next (P : Fields R G) (x : Points G) (b : Dir) (s : List Dir) :
    route P x (b::s) = legAt P x b * route P (hop x b) s := rfl

lemma route_unit (P : Fields R G) (x : Points G) (b : Dir) : route P x [b] = legAt P x b := by
  rw [route_next,route_empty,mul_one]

lemma route_link (P : Fields R G) (x : Points G) (s t : List Dir) :
    route P x (s++t) = route P x s * route P (arrive x s) t := by
  funext a U
  exact (links (P a U)).join _ _ _

lemma route_return (P : Fields R G) (x : Points G) (s : List Dir) :
    route P (arrive x s) (TreeQuotient.rev s) = (route P x s)⁻¹ := by
  funext a U
  exact ((links (P a U)).reverse_along _ s).1

lemma SmoothPatch.word (e : SmoothPatch x P) (h : Beside x y) (s : List Dir) :
    CloseToOne R 2 (route P y s) := by
  induction s generalizing y with
  | nil => exact close_one R _
  | cons b w ih =>
    rw [route_next]
    exact (e.any_leg h b).mul (ih (h.hop b))

def Across (P : Fields R G) (x : Points G) (s t : List Dir) (K : Spins R) :=
  ∀ y, Beside x y → WithFlux R K
    (route P y s * route P (arrive y s) t) (route P y t * route P (arrive y t) s)

lemma Across.swap (h : Across P x s t K) : Across P x t s K⁻¹ :=
  fun _ y => (h _ y).other

lemma Across.zero (e : SmoothPatch x P) (s : List Dir) : Across P x [] s 1 := by
  intro y t
  rw [arrive_empty,route_empty,route_empty,one_mul,mul_one]
  exact no_flux (e.word t s)

lemma Crosses.one (e : Crosses P x b c K) : Across P x [b] [c] K := by
  intro y t
  simp only [route_unit,arrive_next,arrive_empty]
  exact e y t

#print axioms arrive_empty
#print axioms arrive_next
#print axioms arrive_swap
#print axioms arrive_both
#print axioms Beside.arrive
#print axioms route_empty
#print axioms route_next
#print axioms route_unit
#print axioms route_link
#print axioms route_return
#print axioms SmoothPatch.word
#print axioms Across.swap
#print axioms Across.zero
#print axioms Crosses.one

end YMCS.Marked.XJ.Match.Compatible.LocalLift
