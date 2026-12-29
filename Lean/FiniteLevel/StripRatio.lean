import StripFinite
/-!
# The unequal-strip normalization has a finite continuum limit
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}

lemma balance (a b r s : ℕ) :
    Physical.V (rect a b r r) + Physical.V (rect a b s s) =
      2 * Physical.V (rect a b r s) := by
  have h (r s : ℕ) :
      Physical.V (rect a b r s) = area (dim 1 a b) * ((r+1+s+1:ℕ):ℝ) := by
    rw [split_volume,LengthChange.count]
    rfl
  rw [h,h,h]
  push_cast
  ring

theorem weight_eq (e : EvenBox (rect a b r r)) (d : EvenBox (rect a b r s))
    (f : EvenBox (rect a b s s)) (p : Halving.Above 0 β) (l : ℕ) :
    weight β l a b r s = Real.exp
      (Five.readLog 1 l (chart (rect a b r r) β) + Five.readLog 1 l (chart (rect a b s s) β) -
        2 * Five.readLog 1 l (chart (rect a b r s) β)) := by
  rw [Physical.charge e p,Physical.charge f p,Physical.charge d p]
  have g (x y z A B C D : ℝ) (h : A+B=2*C) :
      x-A*D+(y-B*D)-2*(z-C*D) = x+y-2*z := by
    linarith only [congrArg (· * D) h]
  rw [g _ _ _ _ _ _ _ (balance a b r s),Real.exp_sub,Real.exp_add,two_mul,Real.exp_add,← sq,
    Physical.value,Physical.value,Physical.value,
    Real.exp_log (strict_trace _ p.pos.le _).2,Real.exp_log (strict_trace _ p.pos.le _).2,
    Real.exp_log (strict_trace _ p.pos.le _).2]
  rfl

abbrev board (a₀ a₁ u v : ι → ℕ) (i : ι) := rect (a₀ i) (a₁ i) (u i) (v i)

theorem weight_bound (l : ℕ) (e : Family lmt (board a₀ a₁ u u) b₀ L)
    (d : Family lmt (board a₀ a₁ u v) b₀ H) (f : Family lmt (board a₀ a₁ v v) b₀ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in lmt, weight (b₀ i) l (a₀ i) (a₁ i) (u i) (v i) ≤ C := by
  obtain ⟨P,h,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have y := (((e.log_value h).add (f.log_value h)).sub
    ((d.log_value h).const_mul 2)).rexp
  let C := Real.exp (ObservationGrid.relative P 1 L + ObservationGrid.relative P 1 K -
    2*ObservationGrid.relative P 1 H)
  refine ⟨C+1,by unfold C; positivity,?_⟩
  filter_upwards [e.parity,d.good,f.parity,y.eventually_lt_const (lt_add_one C)]
    with i a b c t
  rw [weight_eq a b.1 c b.2]
  exact t.le

#print axioms balance
#print axioms weight_eq
#print axioms weight_bound

end YMCS.Marked.FiniteLevel.Flow.Strips
