import MassProbe

/-!
# The squared norm of a translated word difference at adjacent times
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

lemma curvature_eq (g : Theory l A φ) (x : StateWord) :
    curvature l x = orbit A 0 (CommonTime.delta A (φ x)) := by
  funext n
  simp only [read_energy A g.products g.shifts,orbit,form,map_zero,norm_zero,sub_self,zero_add]

lemma word_curve (g : Theory l A φ) (h : 0 < curvature l w₀ 0) :
    Curve (curvature l w₀) := by
  rw [curvature_eq g] at h ⊢
  rw [orbit,Nat.cast_zero,A.start,A.start] at h
  exact orbit_curve g _ _ h

lemma word_shift (g : Theory l A φ) (x : StateWord) (i j : ℕ) :
    curvature l (advance x i) j = curvature l x (i+j) := by
  rw [read_energy A g.products g.shifts,read_energy A g.products g.shifts,← g.shifts.2,
    CommonTime.commute,← A.law,Nat.cast_add,add_comm (i:ℝ≥0)]

def Step (l : ℕ) (μ : ℝ) :=
  ∀ x : StateWord, curvature l x 1 ≤ exp (-μ)^2 * curvature l x 0

theorem step_iff (s : Scalar l r) : Decay l μ ↔ Step l μ := by
  constructor
  · intro h x
    simpa using h x 1
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  intro h x j
  induction j with
  | zero => simp
  | succ j ih =>
    have y := h (advance x j)
    rw [word_shift g,word_shift g,add_zero] at y
    refine y.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc,← mul_pow,← exp_add,Nat.cast_succ]
    ring_nf

theorem live_iff (s : Scalar l r) (x : StateWord) :
    0 < curvature l x 0 ↔ 0 < curvature l x 1 := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  refine ⟨fun h => (word_curve g h).pos 1,fun h => ?_⟩
  rw [at_zero G g.products g.shifts]
  rw [read_energy G g.products g.shifts] at h
  exact h.trans_le (pow_le_pow_left₀ (norm_nonneg _) (G.contract _ _) _)

#print axioms curvature_eq
#print axioms word_curve
#print axioms word_shift
#print axioms step_iff
#print axioms live_iff

end YMCS.Marked.InfiniteBox.Mass
