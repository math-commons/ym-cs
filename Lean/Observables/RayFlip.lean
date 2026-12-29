import RayPoint

/-!
# The signed correlation changes sign on interchanging the two distances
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
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

lemma facing_inj (p : Label) (b : Bool) (x : ℝ) (h : 0 < t₂) :
    Function.Injective (facing p b x t₂).pos :=
  pair_inj (atom_upper p (by rwa [seat_time])) (atom_upper p (by rwa [clock_two]))

lemma cross_turn (p : Label) (x t : ℝ) :
    shift (spin (facing p false x t)) ![0,t,-x] =
      facing (backLabel p) true t x := by
  unfold facing spin shift pair
  dsimp only
  refine congrArg₂ Plan.mk ?_ ?_
  · funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply,atom,
      Fin.append_left,Fin.append_right]
  funext i j
  induction i using Fin.addCases
  · simp only [Fin.append_left,atom]
    fin_cases j
    · exact zero_add (0:ℝ)
    · change t + t = 2*t
      ring
    change 2*x + -x = x
    ring
  simp only [Fin.append_right,atom,Function.comp_apply]
  fin_cases j
  · exact zero_add (0:ℝ)
  · change -t+t = 0
    ring
  exact zero_add (-x)

def Twist (l : ℕ) (p : Label) (b : Bool) (q : Label) (c : Bool) :=
  ∀ x t : ℝ, 0 < x → 0 < t → overlap l p b x t = -overlap l q c t x

lemma Twist.swap (a : Twist l p₀ b₁ p₁ b₂) : Twist l p₁ b₂ p₀ b₁ := by
  intro x t hx ht
  rw [a _ _ ht hx,neg_neg]

theorem twist_of_parity (l : ℕ) (a : parity 2 p₀ = -parity 2 (backLabel p₀)) :
    Twist l p₀ false (backLabel p₀) true := by
  intro x t _ ht
  have z := facing_inj p₀ false x ht
  rw [overlap,overlap,← rotate_plane l z,plane_translate l (spin_inj z) ![0,t,-x],
    cross_turn,a,neg_mul,Complex.neg_re]

theorem twist_mixed (l : ℕ) : Twist l mixed false (backLabel mixed) true :=
  twist_of_parity l (by rw [mixed_sign,rotated_sign,neg_neg])

#print axioms facing_inj
#print axioms cross_turn
#print axioms Twist.swap
#print axioms twist_of_parity
#print axioms twist_mixed

end YMCS.Marked.InfiniteBox.Elementary
