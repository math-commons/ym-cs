import CloverShellInteriorTube
import CellNoiseCut
/-! The local integral keeps the entire small field and small prediction-error region. Off that region the rule is arbitrary. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

structure Protection where
  impose : ∀ (l : ℕ+) (M : Shape), ℝ → Cut l M → Cut l M
  keep : ∀ l M B c, Forest.Covers (impose l M B c)
    (Forest.exterior (Torus.Cells.fine l M) (radius B)) (Forest.exterior M (radius B)) (radius B)

def coreCut (l : ℕ+) (M : Shape) (B : ℝ) : Cut l M :=
  maskCut (Forest.guardNoise l M (radius B)) (radius B)

def core : Protection where
  impose l M B _ := coreCut l M B
  keep := by
    intro l M B c U V h
    by_cases y : U ∈ Laws.flatSet _ (radius B)
    · by_cases z : V ∈ Laws.flatSet _ (radius B)
      · left
        simp [coreCut,maskCut,y,z,Forest.guardNoise]
        exact fun a b => h (a,b)
      right
      rw [Forest.exterior_one V (show ¬ Forest.flat (radius B) V from z)]
      exact le_add_of_nonneg_left ((Forest.exterior _ _).lo _)
    right
    rw [Forest.exterior_one U (show ¬ Forest.flat (radius B) U from y)]
    exact le_add_of_nonneg_right ((Forest.exterior _ _).lo _)

def Channel.protectedBy (r : Protection) : {M : Shape} → Channel N M → ℝ → Channel N M
  | _, .stay, _ => .stay
  | _, @Channel.step _ l M _ A c h, F =>
    .step (A.protectedBy r (l.val*F)) (r.impose l M F c) h

lemma Route.protected_fits (r : Route p n F W I J A) (z : Protection) :
    Fits (A.protectedBy z F) W I false := by
  induction r with
  | bare => exact ⟨rfl,rfl,rfl⟩
  | @next n N M B s W X Y A _ c hs _ _ ih =>
    obtain ⟨x,y,t⟩ := ih
    exact ⟨congrArg ((Cut.whole l M).applyK s) x,congrArg ((Cut.whole l M).applyK s) y,
      congrArg ((Cut.whole l M).applyK s) t⟩

end MarkFlow

end YMCS.Marked.Shell
end
