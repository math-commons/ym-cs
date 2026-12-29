import LoopTimeLinkEcho
/-!
# Weighted endpoint comparison retaining the link-reflection displacement
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

def LinkedWindow (N : Shape) (w : Tape ℤ) (h : ℤ) (n : ℕ) :=
  0 ≤ h ∧ ∀ x ∈ w, 0 ≤ x.1 ∧ x.1+x.1+((n:ℤ)+2)*h+1 < ((N 2).val:ℤ)

variable {w : Tape ℤ} {h : ℤ} {k : ℕ}

lemma LinkedWindow.front (p : LinkedWindow N w h n)
    (u : k+2 ≤ n) (i : Fin 3) :
    Front N (move ((1+k*h)/2 + i.val*h) w) := by
  intro x m
  obtain ⟨v,y,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,g⟩ := p.2 v y
  let s := (1+(k:ℤ)*h) / 2 + i.val*h
  change 0 ≤ v.1+s ∧ v.1+s+(v.1+s) < ((N 2).val:ℤ)
  have j : 0 ≤ h := p.1
  have d : 0 ≤ s := by unfold s; positivity
  refine ⟨add_nonneg r d,?_⟩
  have q := mul_le_mul_of_nonneg_right
    (show (k:ℤ) + (i.val:ℤ)+(i.val:ℤ) ≤ (n:ℤ)+2 by omega) j
  rw [add_mul,add_mul] at q
  dsimp [s]
  omega

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N)

lemma linked_tilt (a : EvenBox N) (b : 1 ≤ β) (p : LinkedWindow N w h n)
    (u : k+2 ≤ n) (ρ : ℝ) :
    let f := linked β l C w h
    2 * ρ * secondDifference f (k+1) ≤ ρ^2 * secondDifference f k + secondDifference f (k+2) := by
  have e := even_odd_form l C a b _ (p.front u) (d:=(1+(k:ℤ)*h)%2) (by omega)
  refine tilted_hankel e ρ _ _ ?_
  intro i j
  rw [offset,linked]
  congr 1
  push_cast
  rw [add_mul,add_mul]
  omega

theorem linked_compare (a : EvenBox N) (b : 1 ≤ β) (p : LinkedWindow N w h n) {ρ B : ℝ}
    (z : 0 < ρ) (d : secondDifference (linked β l C w h) n ≤ B * ρ^n) :
    ∀ j, j ≤ n → secondDifference (linked β l C w h) j ≤ max 4 B * ρ^j := by
  refine weighted_maximum _ z ?_
    (d.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (fun _ u => linked_tilt l C a b p u ρ)
  have v (j : ℕ) : |linked β l C w h j| ≤ 1 := echo_bound l C a w _
  refine le_trans ?_ (le_max_left _ _)
  unfold secondDifference
  linarith only [(abs_le.mp (v 0)).2,(abs_le.mp (v 1)).1,(abs_le.mp (v 2)).2]

end Bath

#print axioms Bath.LinkedWindow.front
#print axioms Bath.linked_tilt
#print axioms Bath.linked_compare

end YMCS.Torus.WilsonLoop.Time
