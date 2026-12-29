import CloverShellTailParent
/-! Require the input and output of every step to belong to their flat sets. There is no change of the prediction kernel. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

def maskCut (c : Cut l M) (t : ℝ) : Cut l M where
  accept U V := if U ∈ Laws.flatSet _ t ∧ V ∈ Laws.flatSet _ t then c.accept U V else 0
  meas := by
    have v : MeasurableSet {x : Field (Torus.Cells.fine l M) × Field M |
        x.1 ∈ Laws.flatSet _ t ∧ x.2 ∈ Laws.flatSet _ t} :=
      (measurable_fst (Laws.visible _ _)).inter (measurable_snd (Laws.visible _ _))
    exact c.meas.ite v measurable_const
  lo U V := by split; exact c.lo _ _; exact le_rfl
  hi U V := by split; exact c.hi _ _; exact zero_le_one

def Channel.trim (t : ℝ) : {M : Shape} → Channel N M → Channel N M
  | _, .stay => .stay
  | _, .step A c h => .step (A.trim t) (maskCut c t) h

lemma mask_out (c : Cut l M) (s t : ℝ) (U : Field (Torus.Cells.fine l M)) (V : Field M)
    (h : V ∉ Laws.flatSet M t) : (maskCut c t).K s U V = 0 := by
  simp [Cut.K,maskCut,h]

lemma zero_out {s : ℝ} (c : Cut l M) (h : 0 ≤ s)
    (A : Channel N (Torus.Cells.fine l M)) (T : Field N → ℂ)
    {V : Field M} (a : V ∉ Laws.flatSet M t) :
    ((Channel.step A c h).trim t).send T V = 0 := by
  change (maskCut c t).applyK s ((A.trim t).send T) V = 0
  simp [Cut.applyK,mask_out c s t _ V a]

lemma Route.trim_fits (r : Route p n F W I J A) (t : ℝ) :
    Fits (A.trim t) W I false := by
  induction r with
  | bare => exact ⟨rfl,rfl,rfl⟩
  | @next n N M B s W X Y A _ c hs _ _ ih =>
    obtain ⟨x,y,z⟩ := ih
    exact ⟨congrArg ((Cut.whole l M).applyK s) x,congrArg ((Cut.whole l M).applyK s) y,
      congrArg ((Cut.whole l M).applyK s) z⟩

end MarkFlow

end YMCS.Marked.Shell
end
