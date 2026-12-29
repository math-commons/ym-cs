import LoopTimeTileClip
/-!
# Absorbing an arbitrary coincident packet before the empty interval
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open YMCS.Marked.FiniteLevel.Flow
open LengthChange (Port)
variable {a b r : ℕ}
variable {F : Plane.Links (LengthChange.rect a b r r) → ℂ}

def Spare (r : ℕ) (L : Strips.History N) :=
  ∀ A ∈ L, A.atSite 2 = 0 ∨ r+1 ≤ (A.atSite 2).val

lemma recover (A : Layer N 2) (q : A.atSite 2 = 0) (U : Field N) :
    A.fn (Spatial.fill (slice 0 U)) = A.fn U := by
  apply A.depends
  intro y i z h
  have e : i.val < 2 := by fin_cases i <;> first | decide | exact (h rfl).elim
  have g : Plane.join (N:=N) (y 0,y 1) 0 = y := by
    funext j
    fin_cases j
    · rfl
    · rfl
    exact (z.trans q).symm
  rw [Spatial.fill,dif_pos e]
  exact congrArg (fun x => U (x,i)) g

theorem isolate {L : Strips.History N} (u : Spare r L) :
    ∃ (H : Plane.Links N → ℂ) (V : Strips.History N),
      Continuous H ∧ (∀ X, ‖H X‖ ≤ 1) ∧ Strips.behind r V ∧
        ∀ U, Layer.eval L U = H (slice 0 U) * Layer.eval V U := by
  induction L with
  | nil => exact ⟨fun _ => 1,[],continuous_const,by simp,by simp [Strips.behind],by simp⟩
  | cons A L ih =>
    obtain ⟨H,V,c,w,z,h⟩ := ih (fun B m => u B (List.mem_cons_of_mem A m))
    rcases u A List.mem_cons_self with y|y
    · refine ⟨fun X => A.fn (Spatial.fill X) * H X,V,
        (A.cont.comp Spatial.fill_continuous).mul c,
        fun X => (norm_mul _ _).trans_le (mul_le_one₀ (A.bound _) (norm_nonneg _) (w X)),z,?_⟩
      intro U
      simp only [Layer.cons,h,recover _ y,mul_assoc]
    refine ⟨H,A::V,c,w,?_,?_⟩
    · intro B m;rcases List.mem_cons.mp m with rfl|m
      · exact y
      exact z _ m
    intro U
    rw [Layer.cons,h,Layer.cons,mul_left_comm]

end Tile

#print axioms Tile.recover
#print axioms Tile.isolate

end YMCS.Torus.WilsonLoop.Time
