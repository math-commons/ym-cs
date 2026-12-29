import LoopMarkedCrossDirect

/-!
# The true common logarithm has the actual clipped quadratic jet at each root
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



def localJet (s : Scale l m H) (ε δ : ℝ) (O : First l M) (i : I) (x : J → ℂ) :=
  approx (fun j => subst (apart F B i j) S) (subst (rootInput F B i) S) s ε δ x (O (x ∘ e))

def rootPrice4 (s : Scale l m H) (ε δ : ℝ) (i : I) :=
  allowance hσ a (rootInput F B i) (anchor i) s * (High.expense δ 4 * ε^4)

def Fourth (s : Scale l m H) (E : Branch l M β₀ τ D) (t b ε δ : ℝ)
    (O : First l M) (L : Series J) : Prop :=
  ∀ i, ∃ Y : Series J, (∀ r : Here E e t b,
      ev r.x Y = localJet e S F B s ε δ O i r.x) ∧
    ∀ P, cost (outgoing p hσ (anchor i)) (retain P (touch (A i) L - Y)) ≤
        rootPrice4 hσ a F B anchor s ε δ i

variable {O : First l M}
variable (src : ExactFirst s E t b ε δ G O)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

include u c z src w co loc small hb forms
theorem fourth_integral :
    ∃ L, Integrated Here.x (hideAt e A z)
      (markMass (E:=E) (t:=t) (b:=b) e S (∑ j, F j) s G ε δ) univ L ∧
        Incident p hσ A anchor L (rateBill hσ a F B anchor s ε δ) ∧
        Fourth p e hσ a S F A B anchor s E t b ε δ O L := by
  have v (i : I) := direct_log p e u c hσ a S (apart F B i) q (rootInput F B i)
    (anchor i) src.source w (fun x => (apart_local hσ a F q B i x).trans (loc _)) (small i)
  choose Y r j using v
  obtain ⟨L,g,f⟩ := select_integral (actual_masks e A z hb forms)
    (actual_roots p e hσ a S F A B z src.source w co j)
    (fun i => outgoing p hσ (anchor i)) (rateBill hσ a F B anchor s ε δ) r
  refine ⟨L,g,fun i => (f i).2,?_⟩
  intro i
  obtain ⟨Z,r₁,j₁⟩ := direct_cross p e u c hσ a S (apart F B i) q (rootInput F B i)
    (anchor i) src w (fun x => (apart_local hσ a F q B i x).trans (loc _)) (small i)
  refine ⟨Y i - Z,subtract_read e S _ _ (j i) j₁,?_⟩
  intro P
  rw [(f i).1,sub_sub_cancel]
  exact (retain_price _ _ _).trans r₁

theorem fourth_step (free : cut (unionAt B univ) (∑ j, F j) = 0) :
    ∃ L, Whole e S (∑ j, F j) s E t b ε δ G L ∧
      Incident p hσ A anchor L (rateBill hσ a F B anchor s ε δ) ∧
        Fourth p e hσ a S F A B anchor s E t b ε δ O L := by
  obtain ⟨L,g,f⟩ := fourth_integral p e u c hσ a S F q A B z anchor src w co loc small hb forms
  refine ⟨L,⟨g.1,fun r => ?_⟩,f⟩
  rw [← unmarked_mass e S _ A B z co univ free r]
  exact ⟨(g.2 _).1,g.2 r⟩


#print axioms fourth_integral
#print axioms fourth_step
end YMCS.Torus.WilsonLoop.Marked
