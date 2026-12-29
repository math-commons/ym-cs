import LoopMarkedDiscount

/-!
# Recovering each deletion logarithm of any common physical solution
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


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

include co in
omit [Fintype I] [Nonempty I] [Fintype J] in
theorem mark_cut (r : Here E e t b) (i : I) :
    markMass e S (cut (B i) R) s G ε δ r =
      markMass e S R s G ε δ (hideAt e A z {i} r) := by
  apply congrArg (partition (δ/ε))
  funext X
  rw [loaded,loaded,hide_once,increment_cut S R A B co i]
  rfl

omit [Fintype I] [Nonempty I] in
lemma reads_here {L L' : Series J} (hb : 0 < b)
    (forms : ∀ v, ‖v‖ ≤ b → Nonempty (CoreForm E t v))
    (g : ∀ r : Here E e t b, ev r.x L = ev r.x L') : L = L' := by
  let f : Unit → Set J := fun _ => ∅
  have v := actual_masks e f (fun _ _ h => h) hb forms
  apply YMCS.Degrees.germ_ext
  filter_upwards [v.germ] with u h _
  obtain ⟨x,hx⟩ := h
  change ev (rc u) L = ev (rc u) L'
  rw [← hx,g x]

def Rooted (s : Scale l m H) (E : Branch l M β₀ τ D) (t b ε δ : ℝ)
    (G : Field (fine l M) → ℂ) (L : Series J) : Prop :=
  ∀ i, ∀ r : Here E e t b, ev r.x (touch (A i) L) =
    relativeMass e S (cut (B i) R) (touch (B i) R) s G ε δ r

include u c z src w co loc small hb forms
omit [Nonempty I] in
theorem whole_rooted {L : Series J} (free : cut (unionAt B univ) (∑ j, F j) = 0)
    (g : Whole e S (∑ j, F j) s E t b ε δ G L) :
    Rooted e S (∑ j, F j) A B s E t b ε δ G L := by
  have v (i : I) := direct_log p e u c hσ a S (apart F B i) q (rootInput F B i)
    (anchor i) src w (fun x => (apart_local hσ a F q B i x).trans (loc _)) (small i)
  choose Y _ j using v
  have h := actual_roots p e hσ a S F A B z src w co j
  have f : Integrated Here.x (hideAt e A z)
      (markMass (E:=E) (t:=t) (b:=b) e S (∑ j, F j) s G ε δ) univ L := by
    refine ⟨g.1,fun r => ?_⟩
    rw [unmarked_mass e S _ A B z co _ free r]
    exact (g.2 r).2
  intro i r
  rw [recover_log (actual_masks e A z hb forms) h univ f i (mem_univ _),relativeMass,
    mark_cut e S _ A B z co r i,show cut (B i) (∑ j, F j) + touch (B i) (∑ j, F j) =
      ∑ j, F j by unfold touch; abel]
  exact (h i r).2

#print axioms mark_cut
#print axioms reads_here
#print axioms whole_rooted
end YMCS.Torus.WilsonLoop.Marked
