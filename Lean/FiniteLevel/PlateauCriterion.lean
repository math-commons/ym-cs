import PlateauCenter
/-!
# A finite comparison among five shapes with unrestricted splitting of the low states
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def allowanceAt (r : ℕ) := margin r / 7

def offset (F : Box) (r : ℕ) := (log r - F 2 2 2)/8

def normalize (F : Box) (r : ℕ) := Slab.shifted F (offset F r)

def Pass (F : Box) (r : ℕ) := Corners (normalize F r) (r + allowanceAt r)

lemma allowance_pos (r : ℕ) : 0 < allowanceAt r := div_pos (margin_pos r) (by norm_num)

lemma normalize_mid (F : Box) (o : 0 < r) : exp (normalize F r 2 2 2) = r := by
  rw [normalize,Slab.shifted,offset,show F 2 2 2+2*2*2*((log r-F 2 2 2)/8) = log r by ring]
  exact exp_log (by positivity)

lemma trace_shift (w : Trace F) (z : ℝ) : Trace (Slab.shifted F z) := by
  constructor
  · intro t x y i j k
    rw [Slab.shifted,Slab.shifted,w.turn i j k]
    ring
  intro x y i j
  obtain ⟨X,a⟩ := w.lists i j
  refine ⟨_,heat_change (OneSquare.shifted a (-(x*y*z))) ?_⟩
  intro t _
  dsimp only [Slab.shifted]
  ring

lemma shift_zoom (F : Box) (z : ℝ) (n : ℕ) :
    Slab.shifted (zoom (Slab.shifted F z) n) (-((2^n)^3*z)) = zoom F n := by
  funext t x y
  unfold Slab.shifted zoom
  ring

theorem Pass.stable (p : Pass F r) (w : Trace F) (o : 0 < r) :
    Stable (zoom F (doublings r)) r := by
  have a := trace_shift w (offset F r)
  let n := doublings r
  have v := trace_shift (trace_zoom a n) (-((2^n)^3*offset F r))
  have j := stabilize o a v (fun _ i _ k =>
    Corners.patch p a (normalize_mid F o) (margin_pos r).le i k)
  rwa [shift_zoom] at j

#print axioms allowance_pos
#print axioms normalize_mid
#print axioms trace_shift
#print axioms shift_zoom
#print axioms Pass.stable
end YMCS.Marked.FiniteLevel.Plateau
