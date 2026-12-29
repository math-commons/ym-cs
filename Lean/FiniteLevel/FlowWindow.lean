import FlowPanel
/-!
# The dyadic endpoints are successive physical tori on identical lattice counts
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

def stretch (m : ℕ) := 2*m+1
def base (j : ℕ) : ℝ := 16*2^j
def board (k : ℤ) (n m j : ℕ) := ratioLog k (regularGrid m) n (j+1)
def scaleCost (k : ℤ) (n m j : ℕ) := response k (regularGrid m) n (j+1)
def endpoint (k : ℤ) (n m j : ℕ) := ratioLog k (regularGrid m) n j (base j)

lemma base_pos (j : ℕ) : 0 < base j := by unfold base; positivity

lemma stretch_count (m j : ℕ) :
    (regularGrid (stretch m)).count j = (regularGrid m).count (j+1) := by
  simp only [FiveBox.Schedule.count,regularGrid,stretch,pow_succ]
  ring

lemma stretch_lattice (n m i j : ℕ) :
    (regularGrid (stretch m)).lattice (panel n i) j =
      (regularGrid m).lattice (panel n i) (j+1) := by
  funext a
  apply Subtype.ext
  fin_cases a <;> simp [FiveBox.Schedule.lattice,FiveBox.Schedule.mesh,FiveBox.Schedule.side,stretch_count]

lemma upper (k : ℤ) (n m j : ℕ) : board k n m j (2*base j) = endpoint k n m (j+1) := by
  rw [board,endpoint,show 2*base j = base (j+1) by unfold base; rw [pow_succ]; ring]

lemma lower (k : ℤ) (n m j : ℕ) : board k n m j (base j) = endpoint k n (stretch m) j := by
  unfold board endpoint ratioLog
  rw [stretch_lattice,stretch_lattice]

theorem witness (k : ℤ) (n m j : ℕ) :
    ∃ β ∈ Set.Ioo (base j) (2*base j), scaleCost k n m j β * log 2 =
      endpoint k n m (j+1) - endpoint k n (stretch m) j := by
  rw [← upper,← lower]
  exact secant k _ n _ (base_pos _)

def target (P : Period → ℝ) (n m : ℕ) :=
    log (Thin.reading (Five.box P (scale (regularGrid m) n)) (aspect n))

theorem endpoint_limit (p : Candidate 1 l P) (n m : ℕ) :
    Tendsto (endpoint l n m) atTop (𝓝 (target P n m)) := by
  have h := (Thin.raw_limit p one_pos (regularGrid m).pos (scale_pos (regularGrid m) n)
    (aspect_pos n)).comp (panel_limit (regularGrid m) n)
  refine (h.log (exp_pos _).ne').congr fun j => ?_
  rw [Function.comp_apply,panel_raw,Real.log_exp,endpoint,← show (regularGrid m).coupling j =
    base j from grid_coupling _ _]
  rfl

#print axioms stretch_lattice
#print axioms witness
#print axioms endpoint_limit

end YMCS.Marked.FiniteLevel.Flow
