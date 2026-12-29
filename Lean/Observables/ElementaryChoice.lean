import ElementaryScore
import SplitNecessary

/-!
# Either one off-diagonal reading or two diagonal readings suffice
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
open FiniteRead (placedPair validPair Sized threshold octet)
variable {H₀ K₀ σ ε ν : ℝ} {j₀ : Bool} {N₀ : Plan 2} {E₀ : Mesh 1 → ℝ}

def nearPair (j : Bool) : Plan 2 :=
  if j then placedPair (onePoint mixed) (onePoint mixed)
  else placedPair (onePoint diagonal) (onePoint diagonal)

def farPair (j : Bool) : Plan 2 :=
  if j then nearPair true
  else placedPair (advance (onePoint diagonal) 1) (advance (onePoint diagonal) 1)

lemma near_valid (j : Bool) : Valid (nearPair j) := by
  cases j
  · exact validPair (onePoint diagonal) (onePoint diagonal)
  exact validPair (onePoint mixed) (onePoint mixed)

lemma far_valid (j : Bool) : Valid (farPair j) := by
  cases j
  · exact validPair (advance (onePoint diagonal) 1) (advance (onePoint diagonal) 1)
  exact near_valid true

def contrast (j : Bool) (a b : ℂ) := if j then a.re else a.re-b.re
def cost (j : Bool) (α H K : ℝ) := if j then α*H else α*(H+K)
def signal (l : ℕ) (j : Bool) := contrast j (plane l (nearPair j)) (plane l (farPair j))

lemma plane_pair (l : ℕ) (x : StateWord) :
    plane l (placedPair x x) = plane l (pair x.data x.data) :=
  (plane_translate l (pair_inj x.upper x.upper) _).symm

lemma signal_odd (l : ℕ) : signal l true = (plane l (upright mixed 1)).re :=
  congrArg Complex.re (plane_pair l (onePoint mixed))

lemma signal_even (l : ℕ) : signal l false =
    (plane l (upright diagonal 1)).re - (plane l (upright diagonal 2)).re := by
  change (plane l (placedPair (onePoint diagonal) (onePoint diagonal))).re -
    (plane l (placedPair (advance (onePoint diagonal) 1) (advance (onePoint diagonal) 1))).re = _
  have e : clock 1+clock (1:ℝ≥0) = clock 2 := by
    funext i
    by_cases a : i=2 <;> norm_num [clock,a]
  have y : advance (onePoint diagonal) 1 = point diagonal (clock 2) (by rw [clock_two];norm_num) := by
    rw [onePoint,step_point]
    simp only [e]
  rw [plane_pair,plane_pair,y]
  rfl

theorem choice_iff (s : Scalar l r) : Survives l ↔ ∃ j, 0 < signal l j := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [three_iff s,score,← signal_even,← signal_odd]
  constructor
  · intro h
    by_contra! w
    linarith [w true,w false]
  rintro ⟨j,h⟩
  cases j
  · rw [signal_odd,unit_norm g mixed_sign]
    exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
  rw [signal_even,unit_norm g diagonal_sign,double_norm g diagonal_sign]
  exact add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (G.contract 1 _) 2)) h

#print axioms near_valid
#print axioms far_valid
#print axioms plane_pair
#print axioms signal_odd
#print axioms signal_even
#print axioms choice_iff

end YMCS.Marked.InfiniteBox.Elementary
