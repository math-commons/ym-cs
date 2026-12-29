import SlabSwapLate

/-!
# A weighted midpoint inequality from reflection positivity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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

variable {u v : ℝ}

lemma corr_shift (l : ℕ) (a : Fits (move P u) H) (b : Fits (move P v) H) (t : ℝ) :
    corr l P (sides H) u v = corr l P (sides H) (u+t) (v-t) := by
  have y := translation l (a.clear b) (clock t)
  rw [balance] at y
  unfold corr
  rw [y]

lemma oscillation_shift (l : ℕ) (a : Fits (move P u) H) (a' : Fits (move P (u+1)) H)
    (b : Fits (move P v) H) (b' : Fits (move P (v+1)) H) (t : ℝ) :
    oscillation (corr l P (sides H)) u v =
      oscillation (corr l P (sides H)) (u+t) (v-t) := by
  unfold oscillation
  rw [corr_shift l a b t,corr_shift l a' b t,corr_shift l a b' t,corr_shift l a' b' t,
    show u+1+t=u+t+1 by ring,show v+1-t=v-t+1 by ring]

set_option maxHeartbeats 600000 in
lemma oscillation_form (l : ℕ) (a : Fits (move P u) H) (a' : Fits (move P (u+1)) H)
    (b : Fits (move P v) H) (b' : Fits (move P (v+1)) H) (x y : ℝ) :
    let D := oscillation (corr l P (sides H))
    x*y*(D u v + D v u) ≤ x^2*D u u + y^2*D v v := by
  let W := ![move P u,move P (u+1),move P v,move P (v+1)]
  have q : ∀ i, Fits (W i) H := by
    intro i;fin_cases i
    · exact a
    · exact a'
    · exact b
    · exact b'
  have h := (Complex.nonneg_iff.mp (real_form l (mul_pos two_pos a.1) W q
    ![(x:ℂ),-x,-y,y])).1
  have e (t : ℝ) : sign (move P t) = sign P := rfl
  simp [W,Fin.sum_univ_succ,e,Complex.mul_re,Complex.mul_im] at h
  simp only [oscillation,corr,Complex.mul_re]
  linarith only [h]

lemma midpoint_weight (l : ℕ) (μ : ℝ) (a : Fits (move P u) H)
    (b : Fits (move P (u+1)) H) (c : Fits (move P (u+2)) H)
    (d : Fits (move P (u+2+1)) H) :
    let D := oscillation (corr l P (sides H))
    2 * (exp (2*(u+1)*μ)*D (u+1) (u+1)) ≤
      exp (2*u*μ)*D u u + exp (2*(u+2)*μ)*D (u+2) (u+2) := by
  have h := oscillation_form l a b c d (exp (u*μ)) (exp ((u+2)*μ))
  dsimp only at h ⊢
  rw [oscillation_shift l a b c d 1,oscillation_shift l c d a b (-1),
    show u+2-1=u+1 by ring,show u+2+ -1=u+1 by ring,sub_neg_eq_add,
    ← exp_add,← exp_nat_mul,← exp_nat_mul] at h
  push_cast at h
  rw [show u*μ+(u+2)*μ=2*(u+1)*μ by ring,
    ← mul_assoc 2 u,← mul_assoc 2 (u+2)] at h
  linarith only [h]

#print axioms corr_shift
#print axioms oscillation_shift
#print axioms oscillation_form
#print axioms midpoint_weight

end YMCS.Marked.InfiniteBox
