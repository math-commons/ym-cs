import ElementaryOdd

/-!
# Three real two-point functions at prescribed separations test for an excitation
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

def score (l : ℕ) :=
  (plane l (upright diagonal 1)).re - (plane l (upright diagonal 2)).re +
    (plane l (upright mixed 1)).re

lemma unit_norm (g : Theory l A φ) (e : parity 2 p₀ = 1) :
    (plane l (upright p₀ 1)).re = ‖φ (onePoint p₀)‖^2 := by
  have t := congrArg Complex.re (signed_self g p₀ one_pos)
  rw [e,one_mul,← Complex.ofReal_pow,Complex.ofReal_re] at t
  exact t

lemma double_norm (g : Theory l A φ) (e : parity 2 p₀ = 1) :
    (plane l (upright p₀ 2)).re = ‖A.T 1 (φ (onePoint p₀))‖^2 := by
  have t := congrArg Complex.re (signed_self g p₀ (by norm_num : (0:ℝ)<2))
  rw [e,one_mul,← Complex.ofReal_pow,Complex.ofReal_re] at t
  have z : clock 1 + clock (1:ℝ≥0) = clock 2 := by
    funext i
    by_cases h : i=2 <;> norm_num [clock,h]
  rw [g.shifts.2,onePoint,step_point]
  simp only [z]
  exact t

lemma score_eq (g : Theory l A φ) :
    score l = ‖φ (onePoint diagonal)‖^2 - ‖A.T 1 (φ (onePoint diagonal))‖^2 +
      ‖φ (onePoint mixed)‖^2 := by
  rw [score,unit_norm g diagonal_sign,double_norm g diagonal_sign,unit_norm g mixed_sign]

theorem three_iff (s : Scalar l r) : Survives l ↔ 0 < score l := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [score_eq g]
  have d := pow_le_pow_left₀ (norm_nonneg _) (G.contract 1 (ψ (onePoint diagonal))) 2
  constructor
  · intro a
    by_contra! v
    have e := sq_nonneg ‖ψ (onePoint mixed)‖
    have o := fixed_norm G (ψ (onePoint diagonal)) (by linarith)
    have q : ψ (onePoint mixed) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have y : invariant G (ψ (onePoint mixed)) := by rw [q];exact fun t => map_zero _
    exact Constant.no_signal (Quiet.constant (Quiet.of_two s
      ((stationary g _).mp o) ((stationary g _).mp y)) s) a
  intro a
  by_contra b
  have h (p : Label) : Still l p := le_of_not_gt fun u => b ⟨onePoint p,u⟩
  have z := (stationary g (onePoint diagonal)).mpr (h diagonal)
  rw [z,(h mixed).odd g s,norm_zero] at a
  linarith

#print axioms unit_norm
#print axioms double_norm
#print axioms score_eq
#print axioms three_iff

end YMCS.Marked.InfiniteBox.Elementary
