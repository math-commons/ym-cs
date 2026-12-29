import ElementaryPoint

/-!
# If the six differences vanish, every one-point vector is stationary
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

def Quiet (l : ℕ) := ∀ p : Label, curvature l (onePoint p) 0 ≤ 0

lemma Quiet.fixed (h : Quiet l) (g : Theory l A φ) (p : Label) (a : 0 < u 2) :
    invariant A (φ (point p u a)) := by
  let t : ℝ≥0 := ⟨u 2,a.le⟩
  have b : 0 < clock 1 2 := by rw [clock_two];norm_num
  have v : invariant A (φ (advance (onePoint p) t)) := by
    have y := (stationary g (onePoint p)).mpr (h p)
    rw [← g.shifts.2,y]
    exact y
  have z := (stationary g _).mp v
  have e : (u+clock (1:ℝ≥0)) 2 = (clock 1 + clock t) 2 := by
    rw [Pi.add_apply,Pi.add_apply,clock_two,clock_two,clock_two,NNReal.coe_one]
    exact add_comm _ _
  apply invariant_earlier g _ 1
  rw [g.shifts.2]
  apply (stationary g _).mpr
  have d (j : ℕ) : response l (advance (point p u a) 1) j =
      response l (advance (onePoint p) t) j := same_height l p (above a 1) (above b t) e j
  simp only [curvature,d]
  exact z

def Parallel (u v : Period) := ∀ k, k ≠ 2 → u k = v k

lemma Quiet.parallel (h : Quiet l) (g : Theory l A φ) (p : Label) (a : 0 < u 2) (b : 0 < v 2)
    (e : Parallel u v) : φ (point p u a) = φ (point p v b) := by
  let r : ℝ≥0 := ⟨u 2,a.le⟩
  let s : ℝ≥0 := ⟨v 2,b.le⟩
  have d : u+clock s = v+clock r := by
    funext k
    by_cases o : k = 2
    · subst k
      rw [Pi.add_apply,Pi.add_apply,clock_two,clock_two]
      exact add_comm _ _
    simp [clock,o,e k o]
  have y : advance (point p u a) s = advance (point p v b) r := by
    rw [step_point,step_point]
    simp only [d]
  rw [← h.fixed g p a s,← h.fixed g p b r,g.shifts.2,g.shifts.2,y]

lemma point_sign (p : Label) (u v : Period) :
    InfiniteBox.sign (atom p u) = InfiniteBox.sign (atom p v) := rfl

lemma pair_same (g : Theory l A φ) (x : StateWord) (p : Label) (a : 0 < u 2) (b : 0 < v 2)
    (h : φ (point p u a) = φ (point p v b)) :
    plane l (pair x.data (atom p u)) = plane l (pair x.data (atom p v)) := by
  have d := congrArg (fun y => ⟪y,φ x⟫_ℂ) h
  simp only [g.products.inner] at d
  have z : InfiniteBox.sign (point p u a).data ≠ 0 :=
    norm_pos_iff.mp ((FiniteRead.parity_unit _).symm ▸ one_pos)
  exact mul_left_cancel₀ z d

#print axioms Quiet.fixed
#print axioms Quiet.parallel
#print axioms point_sign
#print axioms pair_same

end YMCS.Marked.InfiniteBox.Elementary
