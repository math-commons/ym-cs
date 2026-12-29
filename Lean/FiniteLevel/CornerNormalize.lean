import CornerLine
/-!
# A common volume subtraction chosen from the largest cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

def slope (F : Logs) (L : ℕ) := F (L,L,L) / (L:ℝ)^3

def value (F : Logs) (L : ℕ) (s : Shape3) :=
  exp (F s - slope F L * vol s)

def change (F : Logs) (L x y : ℕ) :=
  exp ((FiveBox.bulk F - slope F L)*x*y)

def weights (B : Schedule) (l j L x y i : ℕ) :=
  change (B.logs l j) L x y * B.scaledWeights l j x y i

lemma at_top (F : Logs) (h : 0 < L) : value F L (L,L,L) = 1 := by
  have z : (L:ℝ)^3 ≠ 0 := by positivity
  simp only [value,slope,vol,show (L:ℝ)*L*L = (L:ℝ)^3 by ring,div_mul_cancel₀ _ z,sub_self,exp_zero]

lemma reprime (F : Logs) (L t x y : ℕ) :
    value F L (t,x,y) = change F L x y ^ t * primed F (t,x,y) := by
  rw [value,change,primed,← exp_nat_mul,← exp_add]
  simp only [vol]
  congr 1
  ring

lemma line (B : Schedule) (l j L x y : ℕ) :
    Padded (fun t => value (B.logs l j) L (t,x,y)) (weights B l j L x y) := by
  have h := B.line l j x y
  have p : 0 < change (B.logs l j) L x y := exp_pos _
  refine ⟨fun i => mul_nonneg p.le (h.1 i),
    fun _ _ g => mul_le_mul_of_nonneg_left (h.2.1 g) p.le,?_⟩
  intro t g
  simp only [weights,mul_pow,reprime]
  exact (h.2.2 t g).mul_left _

lemma turn (h : CyclicLogs F) (p : 0 < t) (i : 0 < x) (k : 0 < y) :
    value F L (t,x,y) = value F L (y,t,x) := by
  rw [value,value,h _ _ _ p i k]
  simp only [vol]
  ring_nf

#print axioms at_top
#print axioms reprime
#print axioms line
#print axioms turn
end YMCS.Marked.FiniteLevel.Corner
