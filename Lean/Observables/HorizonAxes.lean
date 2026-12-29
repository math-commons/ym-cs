import HorizonTurn

/-!
# Translation along the active coordinate has no transverse displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

def axis (k : Axis) (x : ℝ) : Period := fun i => if i=k then x else 0

lemma axial (k : Axis) (x : ℝ) : axis k x k = x := if_pos rfl

lemma axial_add (k : Axis) (x y : ℝ) : axis k (x+y) = axis k x + axis k y := by
  funext i
  simp only [axis,Pi.add_apply]
  split <;> simp

lemma flat_axial (u : k ≠ 2) (x : ℝ) : flat (axis k x) = axis k x := by
  funext i
  by_cases q : i = 2
  · simp [flat,q,axis,Ne.symm u]
  simp [flat,q]

lemma Action.same (h : Action φ U) (a : Realizes l φ) (e : flat u = flat v) :
    U u = U v := by
  apply ContinuousLinearMap.ext_on a.dense
  rintro _ ⟨j,rfl⟩
  rw [h.2,h.2]
  simp only [travel,e]

lemma Action.along (h : Action φ U) (a : Realizes l φ) {σ : Axis ≃ Axis}
    (w : σ 2 = k) (t : ℝ) (x : E) : U (axis k t ∘ σ) x = x := by
  have i : flat (axis k t ∘ σ) = flat 0 := by
    funext j
    simp only [flat,axis,Function.comp_apply,Pi.zero_apply,← w,σ.apply_eq_iff_eq]
    split <;> simp_all
  rw [h.same a i,h.zero a]

lemma Action.reverse (h : Action φ U) (a : Realizes l φ) (u : Period) (x y : E) :
    ⟪x,U u y⟫_ℂ = ⟪U (-u) x,y⟫_ℂ := by
  rw [← h.inner a (-u) x (U u y),← h.add a,neg_add_cancel,h.zero a]

#print axioms axial
#print axioms axial_add
#print axioms flat_axial
#print axioms Action.same
#print axioms Action.along
#print axioms Action.reverse

end YMCS.Marked.InfiniteBox.Space
