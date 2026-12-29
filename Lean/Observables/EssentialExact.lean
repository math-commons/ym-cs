import EssentialThreshold

/-!
# The essential norm of time translation and noncompactness in infinite volume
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

variable [CompleteSpace E] {K₀ : E →L[ℂ] E}

theorem compact_lower (s : Scalar l r) (a : Survives l) (g : Theory l A φ)
    (t : ℝ≥0) (p : 0 < t) (c : IsCompactOperator K₀) :
    exp (-(t:ℝ)*Mass.gap l) ≤ ‖A.T t-K₀‖ := by
  by_contra! y
  have e : Continuous (fun m : ℝ => exp (-(t:ℝ)*m)) := by fun_prop
  have d := e.continuousAt (x:=Mass.gap l) |>.continuousWithinAt (s:=Set.Ioi (Mass.gap l))
  obtain ⟨ν,h,i⟩ := ((d.eventually (lt_mem_nhds y)).and self_mem_nhdsWithin).exists
  have b : Mass.gap l < ν := i
  exact b.not_ge ((compact_threshold s a g t p ((Mass.gap_pos s a).trans b)).mp
    ⟨K₀,c,le_of_lt h⟩)

theorem essential_norm (s : Scalar l r) (a : Survives l) (g : Theory l A φ)
    (t : ℝ≥0) (p : 0 < t) :
    ‖A.T t-vacuumPart A‖ = exp (-(t:ℝ)*Mass.gap l) ∧
    IsLeast {x : ℝ | ∃ K : E →L[ℂ] E, IsCompactOperator K ∧ ‖A.T t-K‖ = x}
      (exp (-(t:ℝ)*Mass.gap l)) := by
  have b := compact_projection s g
  have e := (decay_upper (Mass.exact_gap s a g).2.1 t).antisymm (compact_lower s a g t p b)
  exact ⟨e,⟨_,b,e⟩,fun _ ⟨_,c,w⟩ => (compact_lower s a g t p c).trans_eq w⟩

theorem noncompact_iff (s : Scalar l r) (g : Theory l A φ) (t : ℝ≥0) (p : 0 < t) :
    ¬ IsCompactOperator (A.T t) ↔ Survives l := by
  refine ⟨fun h => ?_,fun a b => ?_⟩
  · by_contra e
    apply h
    have w : A.T t = vacuumPart A := by
      ext x
      have f : x - vacuumPart A x = 0 := by
        by_contra d
        exact e (g.active.mp ⟨_,vac_rest A x,d⟩)
      exact sub_eq_zero.mp (by rw [show A.T t x - vacuumPart A x = A.T t (x-vacuumPart A x)
        from remove A t x,f,map_zero])
    rw [w]
    exact compact_projection s g
  have v := compact_lower s a g t p b
  rw [sub_self,norm_zero] at v
  exact (exp_pos _).not_ge v

#print axioms compact_lower
#print axioms essential_norm
#print axioms noncompact_iff

end YMCS.Marked.InfiniteBox.Space
