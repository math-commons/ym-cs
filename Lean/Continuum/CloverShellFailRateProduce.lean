import CloverShellFailRateMarks
/-! Retain the forward chain on the same ledger that supplies the signed classical and quantum rows. -/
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
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

def Guided (p : Setup l τ k) (n : ℕ) (F : ℝ) (J : Laws M) :=
  ∃ I, Forest.ForwardHistory l τ p.r₀ p.r₀ k n F (Combined.Axial.source l k M F n) I J

lemma guided_produce (ready : TrialEquipped p γ D P H₀) (f : p.B ≤ F) (n : ℕ) (M : Shape)
    (ht : 0 < τ) (tall : Forest.Tall p.m M) :
    ∃ J X, Produced p γ D P H₀ n M F J X ∧ Guided p n F J := by
  obtain ⟨z,W,e,g,rates,stage,_,⟨v,_,bal,_,_,tr,_,all⟩,q,tests⟩ := ready n M F f
  subst M F
  obtain ⟨I,J,T,plan,loc,_⟩ := all n le_rfl
  have ad := (tests tall v I J T plan bal loc).1
  have a := plan.chain ht ad
  refine ⟨J,_,.last q bal tr rates stage plan.run.tested
    ⟨_,path_of_prefix q bal le_rfl plan⟩,I,?_⟩
  have t : (z 0).coupling = (z n).coupling*l.val^n := by simpa using rates 0 (Nat.zero_le _)
  rw [Combined.Axial.source,← plan.source_grid,← t]
  exact a

end MarkFlow

end YMCS.Marked.Shell
end
