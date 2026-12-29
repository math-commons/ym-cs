import HorizonStationary

/-!
# Exponential cluster bounds with arbitrary transverse displacement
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

def Tail (μ : ℝ) (f : Period → ℂ) (k : Axis) (z : ℂ) :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ u, B ≤ u k → ‖f u-z‖ ≤ C*exp (-μ*u k)

variable {Z₁ Z₂ : ℂ} {f₁ : Period → ℂ}

lemma Tail.limit (v : 0 < μ) (q : Tail μ f₁ k Z₁) {γ : ℝ → Period}
    (t : Tendsto (fun i => γ i k) atTop atTop) :
    Tendsto (fun i => f₁ (γ i)) atTop (𝓝 Z₁) := by
  obtain ⟨b,c,_,p⟩ := q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((t.eventually
    (eventually_ge_atTop b)).mono fun _ i => p _ i) ((Cylinder.exp_fades v c).comp t)

lemma Tail.same (v : 0 < μ) {k' : Axis} (a : Tail μ f₁ k Z₁) (b : Tail μ f₁ k' Z₂) :
    Z₁ = Z₂ :=
  tendsto_nhds_unique (a.limit (γ:=fun t _ => t) v tendsto_id)
    (b.limit (γ:=fun t _ => t) v tendsto_id)

theorem tail [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (q : Gap A μ) (a : Function.Injective P.pos) (d : Function.Injective D.pos)
    (k : Axis) : ∃ z : ℂ, Tail μ (corr l P D) k z := by
  obtain ⟨σ,x,y,b,c,_,z,p⟩ := picture h g a d k
  refine ⟨c * ⟪y,vacuumPart A x⟫_ℂ,b,‖y‖ * ‖x-vacuumPart A x‖ * exp (μ*b),by positivity,?_⟩
  intro u e
  rw [(p u e).2,← mul_sub,norm_mul,z,one_mul]
  refine (stationary_cluster s h g q x y ⟨u k-b,sub_nonneg.mpr e⟩ (u ∘ σ)).trans_eq ?_
  rw [mul_assoc _ (exp _),← exp_add,show μ*b+ -μ*u k = -(u k-b)*μ by ring]
  rw [mul_comm (exp _) ‖x-vacuumPart A x‖,← mul_assoc]
  rfl

theorem common_tail [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (v : 0 < μ) (q : Gap A μ) (a : Function.Injective P.pos) (d : Function.Injective D.pos) :
    ∃ z : ℂ, ∀ k, Tail μ (corr l P D) k z := by
  obtain ⟨z,w⟩ := tail s h g q a d 2
  refine ⟨z,fun k => ?_⟩
  obtain ⟨t,b⟩ := tail s h g q a d k
  rwa [w.same v b]

#print axioms Tail.limit
#print axioms Tail.same
#print axioms tail
#print axioms common_tail

end YMCS.Marked.InfiniteBox.Space
