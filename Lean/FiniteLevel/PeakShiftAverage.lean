import PeakShiftCompose
/-!
# Averaging in all directions with explicit prices for derivatives and commutations
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
structure Averager (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (J : E →ₗ[ℝ] E) (b m : ℝ) : Prop where
  short : Short J
  moved : ∀ i, Slides h (A i) J b
  deriv : ∀ i, Regular h (A i) J m
  cost : 0 ≤ b
  high : 0 ≤ m

def box (A : I → E ≃ₗᵢ[ℝ] E) (n : ℕ) := sweep A n univ.toList

def loss (I : Type) [Fintype I] (n : ℕ) (h c : ℝ) :=
  (Fintype.card I:ℝ)*(n*(h*c))

theorem box_bounds (hn : 0 < n) (hh : 0 < h) (hc : 0 ≤ c)
    (curve : ∀ i j, Curved h (A i) (A j) c) :
    Averager h A (box A n) (loss I n h c) (loss I n h c + 2/(n*h)) := by
  have p : 0 ≤ loss I n h c := by unfold loss; positivity
  refine ⟨sweep_short hn _ _,?_,?_,p,by positivity⟩
  · intro i
    simpa [box,loss] using sweep_slide hn hh hc (curve i) univ.toList
  intro i
  simpa [box,loss] using sweep_smooth hn hh hc i (curve i) univ.toList (by simp)

omit [Fintype I] in
theorem Averager.twice (p : Averager h A J b m) :
    Averager h A (J.comp J) (2*b) m := by
  refine ⟨p.short.comp p.short,?_,fun i => (p.deriv i).post p.short p.high,
    mul_nonneg (by norm_num) p.cost,p.high⟩
  intro i
  rw [two_mul]
  exact (p.moved i).comp (p.moved i) p.short p.short p.cost

omit [Fintype I] in
theorem Averager.back (p : Averager h A J b m) :
    Averager h (backwards A) J b m :=
  ⟨p.short,fun i => (p.moved i).symm,fun i => (p.deriv i).symm,p.cost,p.high⟩

#print axioms box_bounds
#print axioms Averager.twice
#print axioms Averager.back

end YMCS.Peak.Shift
