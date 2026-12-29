import HorizonRepresent

/-!
# Cyclic rotation turns every large axial separation into positive time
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

lemma spin_joint (P : Plan m) (D : Plan n) (u : Period) :
    spin (joined P D u) = joined (spin P) (spin D) (u ∘ cyc) := by
  unfold spin joined
  congr 1
  · funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply,
      Fin.append_left,Fin.append_right]
  funext i
  induction i using Fin.addCases <;> simp only [shift,Function.comp_apply,
    Fin.append_left,Fin.append_right]

theorem Picture.turn (v : Picture U A l (spin P) (spin D) k) :
    Picture U A l P D (cyc k) := by
  obtain ⟨σ,x,y,b,c,e,z,f⟩ := v
  refine ⟨σ.trans cyc,x,y,b,c,by simp [e],z,?_⟩
  intro u i
  obtain ⟨a,d⟩ := f (u ∘ cyc) i
  rw [← spin_joint] at a
  have t : Function.Injective (joined P D u).pos :=
    fun _ _ w => a (congrArg (fun v : Period => v ∘ cyc) w)
  refine ⟨t,?_⟩
  rw [corr,← rotate_plane l t,spin_joint]
  exact d

theorem picture (h : Action φ U) (g : Theory l A φ) (a : Function.Injective P.pos)
    (d : Function.Injective D.pos) (k : Axis) : Picture U A l P D k := by
  fin_cases k
  · exact (time_picture h g (spin_inj a) (spin_inj d)).turn
  · exact (time_picture h g (spin_inj (spin_inj a)) (spin_inj (spin_inj d))).turn.turn
  exact time_picture h g a d

#print axioms spin_joint
#print axioms Picture.turn
#print axioms picture

end YMCS.Marked.InfiniteBox.Space
