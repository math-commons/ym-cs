import LoopMarkedDirect

/-!
# Uniform one-step signed coefficients at the full substitution radius
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

variable [Fintype I] [Nonempty I] [Fintype J]
    (anchor : I → Site (fine l M))

def rateBill (s : Scale l m H) (ε δ : ℝ) (i : I) :=
  allowance hσ a (rootInput F B i) (anchor i) s * (1048576*ε/δ)^2

variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

include u c z src w co loc small hb forms
theorem direct_integral :
    ∃ L, Integrated Here.x (hideAt e A z)
      (markMass (E:=E) (t:=t) (b:=b) e S (∑ j, F j) s G ε δ) univ L ∧
        Incident p hσ A anchor L (rateBill hσ a F B anchor s ε δ) := by
  have v (i : I) := direct_log p e u c hσ a S (apart F B i) q (rootInput F B i)
    (anchor i) src w (fun x => (apart_local hσ a F q B i x).trans (loc _)) (small i)
  choose Y r j using v
  obtain ⟨L,g,f⟩ := select_integral (actual_masks e A z hb forms)
    (actual_roots p e hσ a S F A B z src w co j)
    (fun i => outgoing p hσ (anchor i)) (rateBill hσ a F B anchor s ε δ) r
  exact ⟨L,g,fun i => (f i).2⟩

theorem direct_step (free : cut (unionAt B univ) (∑ j, F j) = 0) :
    ∃ L, Whole e S (∑ j, F j) s E t b ε δ G L ∧
      Incident p hσ A anchor L (rateBill hσ a F B anchor s ε δ) := by
  obtain ⟨L,g,f⟩ := direct_integral p e u c hσ a S F q A B z anchor src w co loc small hb forms
  refine ⟨L,⟨g.1,fun r => ?_⟩,f⟩
  rw [← unmarked_mass e S _ A B z co univ free r]
  exact ⟨(g.2 _).1,g.2 r⟩

#print axioms direct_integral
#print axioms direct_step
end YMCS.Torus.WilsonLoop.Marked
