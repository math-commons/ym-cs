import LevelRepeatStep
/-!
# One cutoff for the angular estimates on arbitrarily many noninitial steps
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Repeat
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {i : ℕ} {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate i P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
open Weighted
variable {I : Laws (fine l M)} {a b d ρ θ D₀ : ℝ} {ht : 0 < t} {γ : Grid D₀ θ k l.val}
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open Real
def Later (P : Plan l 1) (ht : 0 < t) (J ρ h a δ ε K : ℝ) (k : ℕ) (β : ℝ) :=
  ∀ {i : ℕ} {M : Shape} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {C : Schur.Cov (fine l M)} {G : Dens (fine l M)} {F : Dens M}
      {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate i P.t β A G)},
    P.Has i (fine l M) β C A G → KernelAt P i G F B E →
    Tent.LocalCorrection ht J ρ h β k I (candidate i P.t β A G) →
    SignedInput.Rows I ht J ρ h k → Source.Check ε K k E I a δ (√(β/l.val))⁻¹

theorem all (P : Plan l 1) (hl : 2 ≤ l.val) (he : 0 < ε)
    (ht : 0 < t) (ph : 0 < h) (hy : h ≤ P.y) (hy₀ : 0 < ρ) (hp : h ≤ ρ) (J : ℝ) :
    ∃ a upper, 0 < a ∧ a ≤ h ∧ 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
      ∃ K, 0 ≤ K ∧ ∀ k : ℕ, 1 ≤ k → ∀ β, 0 < β → K*k/β ≤ ε/4 →
        Later P ht J ρ h a δ ε K k β := by
  obtain ⟨g⟩ := scheme P ht h
  obtain ⟨q,v,good⟩ := uniform P hl g.small g.s.window.e
  obtain ⟨w,p,f⟩ := Dressed.fixed g.s P.L he
  refine ⟨min q h,w,lt_min v ph,min_le_right _ _,p,?_⟩
  intro δ hd le
  obtain ⟨cut,bill⟩ := f δ hd le
  refine ⟨Dressed.constantAt g.s J δ,Dressed.constantAt_nn _ _ hd,?_⟩
  intro k hk β hb small i M I A C G F B E old link real phase
  exact step g ph hy hy₀ hp (good _ (lt_min v ph) (min_le_left _ _))
    hd he cut bill hk hb small old link real phase

#print axioms all

end Repeat

end YMCS.Level.PureGuard
