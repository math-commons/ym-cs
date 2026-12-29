import ElementarySix

/-!
# Stationarity at a single label and the equality case of contraction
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

def Still (l : ℕ) (p : Label) := curvature l (onePoint p) 0 ≤ 0

lemma Still.fixed (h : Still l p₀) (g : Theory l A φ) (a : 0 < u 2) :
    invariant A (φ (point p₀ u a)) := by
  let t : ℝ≥0 := ⟨u 2,a.le⟩
  have b : 0 < clock 1 2 := by rw [clock_two];norm_num
  have v : invariant A (φ (advance (onePoint p₀) t)) := by
    have y := (stationary g (onePoint p₀)).mpr h
    rw [← g.shifts.2,y]
    exact y
  have z := (stationary g _).mp v
  have e : (u+clock (1:ℝ≥0)) 2 = (clock 1 + clock t) 2 := by
    rw [Pi.add_apply,Pi.add_apply,clock_two,clock_two,clock_two,NNReal.coe_one]
    exact add_comm _ _
  apply invariant_earlier g _ 1
  rw [g.shifts.2]
  apply (stationary g _).mpr
  have d (j : ℕ) : response l (advance (point p₀ u a) 1) j =
      response l (advance (onePoint p₀) t) j := same_height l p₀ (above a 1) (above b t) e j
  simp only [curvature,d]
  exact z


lemma Still.parallel (h : Still l p₀) (g : Theory l A φ) (a : 0 < u 2) (b : 0 < v 2)
    (e : Parallel u v) : φ (point p₀ u a) = φ (point p₀ v b) := by
  let r : ℝ≥0 := ⟨u 2,a.le⟩
  let s : ℝ≥0 := ⟨v 2,b.le⟩
  have d : u+clock s = v+clock r := by
    funext k
    by_cases o : k = 2
    · subst k
      rw [Pi.add_apply,Pi.add_apply,clock_two,clock_two]
      exact add_comm _ _
    simp [clock,o,e k o]
  have y : advance (point p₀ u a) s = advance (point p₀ v b) r := by
    rw [step_point,step_point]
    simp only [d]
  rw [← h.fixed g a s,← h.fixed g b r,g.shifts.2,g.shifts.2,y]


lemma fixed_norm (A : CommonTime.Flow E) (x : E) (h : ‖x‖^2 ≤ ‖A.T 1 x‖^2) :
    invariant A x := by
  have w := pow_le_pow_left₀ (norm_nonneg _) (CommonTime.decreasing A
    (by norm_num : (1:ℝ≥0)/2 ≤ 1) x) 2
  have o : ⟪x,A.T 1 x⟫_ℂ = ⟪A.T (1/2) x,A.T (1/2) x⟫_ℂ := by
    rw [A.symm,← A.law,add_halves]
  apply CommonTime.invariant_of_one A
  have e : ‖x - A.T 1 x‖^2 ≤ 0 := by
    rw [norm_sub_sq (𝕜:=ℂ),o,inner_self_eq_norm_sq]
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm e (sq_nonneg _))))).symm

#print axioms Still.fixed
#print axioms Still.parallel
#print axioms fixed_norm

end YMCS.Marked.InfiniteBox.Elementary
