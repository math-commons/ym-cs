import WideBudget
/-!
# The same volume subtraction for all ordinary and shifted readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

def value (F : Logs) (a : ℝ) (s : Shape3) :=
  exp (F s - a * vol s)

def change (F : Logs) (a : ℝ) (x y : ℕ) :=
  exp ((FiveBox.bulk F - a)*x*y)

def weights (B : Schedule) (l j : ℕ) (a : ℝ) (x y i : ℕ) :=
  change (B.logs l j) a x y * B.scaledWeights l j x y i

lemma reprime (F : Logs) (t x y : ℕ) :
    value F p (t,x,y) = change F p x y ^ t * primed F (t,x,y) := by
  rw [value,change,primed,← exp_nat_mul,← exp_add]
  simp only [vol]
  congr 1
  ring

lemma line (p : ℝ) (B : Schedule) (l j : ℕ) (x y : ℕ) :
    Padded (fun t => value (B.logs l j) p (t,x,y)) (weights B l j p x y) := by
  have h := B.line l j x y
  have p : 0 < change (B.logs l j) p x y := exp_pos _
  refine ⟨fun i => mul_nonneg p.le (h.1 i),
    fun _ _ g => mul_le_mul_of_nonneg_left (h.2.1 g) p.le,?_⟩
  intro t g
  simp only [weights,mul_pow,reprime]
  exact (h.2.2 t g).mul_left _

lemma turn (h : CyclicLogs F) (p₁ : 0 < t) (i : 0 < x) (k : 0 < y) :
    value F p (t,x,y) = value F p (y,t,x) := by
  rw [value,value,h _ _ _ p₁ i k]
  simp only [vol]
  ring_nf

#print axioms reprime
#print axioms line
#print axioms turn

end YMCS.Marked.FiniteLevel.WindowTest
