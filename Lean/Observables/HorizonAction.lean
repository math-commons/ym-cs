import HorizonExtend

/-!
# The spatial group law and commutation with time evolution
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

lemma Action.zero (h : Action φ U) (a : Realizes l φ) (x : E) : U 0 x = x := by
  suffices U 0 = ContinuousLinearMap.id ℂ E by rw [this];rfl
  apply ContinuousLinearMap.ext_on a.dense
  rintro _ ⟨j,rfl⟩
  rw [h.2,travel_zero];rfl

lemma Action.add (h : Action φ U) (a : Realizes l φ) (u v : Period) (x : E) :
    U (u+v) x = U u (U v x) := by
  suffices U (u+v) = (U u).comp (U v) by rw [this];rfl
  apply ContinuousLinearMap.ext_on a.dense
  rintro _ ⟨j,rfl⟩
  rw [ContinuousLinearMap.comp_apply,h.2,h.2,h.2,travel_add,add_comm]

lemma Action.bound (h : Action φ U) (u : Period) (x : E) : ‖U u x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _ (h.1 u) x).trans_eq (one_mul _)

lemma Action.norm (h : Action φ U) (a : Realizes l φ) (u : Period) (x : E) : ‖U u x‖ = ‖x‖ := by
  have f := h.bound (-u) (U u x)
  rw [← h.add a,neg_add_cancel,h.zero a] at f
  exact (h.bound u x).antisymm f

lemma Action.inner (h : Action φ U) (a : Realizes l φ) (u : Period) (x y : E) :
    ⟪U u x,U u y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let f : E →ₗᵢ[ℂ] E := ⟨(U u).toLinearMap,h.norm a u⟩
  exact f.inner_map_map x y

lemma Action.time (h : Action φ U) (g : Theory l A φ) (u : Period) (t : ℝ≥0) (x : E) :
    U u (A.T t x) = A.T t (U u x) := by
  suffices (U u).comp (A.T t) = (A.T t).comp (U u) by
    exact DFunLike.congr_fun this x
  apply ContinuousLinearMap.ext_on g.products.dense
  rintro _ ⟨j,rfl⟩
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.2,g.shifts.2,
    h.2,g.shifts.2,commute]

lemma Action.fixed (h : Action φ U) (g : Theory l A φ) (u : Period) (e : invariant A w₁) :
    invariant A (U u w₁) := fun t => by rw [← h.time g,e t]

#print axioms Action.zero
#print axioms Action.add
#print axioms Action.bound
#print axioms Action.norm
#print axioms Action.inner
#print axioms Action.time
#print axioms Action.fixed

end YMCS.Marked.InfiniteBox.Space
