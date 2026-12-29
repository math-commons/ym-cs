import LoopMarkedUnloaded

/-!
# The common physical generating function and uniform marked Taylor coefficients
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

def slotPrice (ξ ε δ : ℝ) (i : I) :=
  ticket hσ a (rootInput F B i) (anchor i) ξ * (1048576*ε/δ)^2

def Whole (s : Scale l m H) (E : Branch l M β₀ τ D) (t b ε δ : ℝ)
    (G : Field (fine l M) → ℂ) (L : Series J) : Prop :=
  ev 0 L = 0 ∧ ∀ r : Here E e t b,
    partition (δ/ε) (signedPacket r.form G ε (δ/ε)) ≠ 0 ∧
    markMass e S R s G ε δ r ≠ 0 ∧
    Complex.exp (ev r.x L) = markMass e S R s G ε δ r /
      partition (δ/ε) (signedPacket r.form G ε (δ/ε))

def Incident (L : Series J) (price : I → ℝ) : Prop :=
  ∀ i, ∀ P, cost (outgoing p hσ (anchor i)) (touch (A i) (retain P L)) ≤ price i

variable (src : ExactSource s E t b ε δ G) (h : 0 ≤ ξ)
    (w : Allows p hσ a S ξ) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x * (2*ξ) ≤ 1/2)
    (small : ∀ i, ticket hσ a (rootInput F B i) (anchor i) ξ ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

include u c z src h w co loc small hb forms

theorem step_integral :
    ∃ L, Integrated Here.x (hideAt e A z)
      (markMass (E:=E) (t:=t) (b:=b) e S (∑ j, F j) s G ε δ) univ L ∧
        Incident p hσ A anchor L (slotPrice hσ a F B anchor ξ ε δ) := by
  have z₁ := mul_nonneg zero_le_two h
  have v (i : I) := log_inherited p e u c hσ a S (apart F B i) q (rootInput F B i)
    (anchor i) src h w (fun x => (mul_le_mul_of_nonneg_right (apart_local hσ a F q B i x)
      z₁).trans (loc _)) (small i)
  choose Y r j using v
  obtain ⟨L,g,f⟩ := select_integral (actual_masks e A z hb forms)
    (actual_roots p e hσ a S F A B z src (w.grants p hσ a S) co j)
    (fun i => outgoing p hσ (anchor i)) (slotPrice hσ a F B anchor ξ ε δ) r
  exact ⟨L,g,fun i => (f i).2⟩

theorem one_step (free : cut (unionAt B univ) (∑ j, F j) = 0) :
    ∃ L, Whole e S (∑ j, F j) s E t b ε δ G L ∧
      Incident p hσ A anchor L (slotPrice hσ a F B anchor ξ ε δ) := by
  obtain ⟨L,g,f⟩ := step_integral p e u c hσ a S F q A B z anchor src h w co loc small hb forms
  refine ⟨L,⟨g.1,fun r => ?_⟩,f⟩
  rw [← unmarked_mass e S _ A B z co univ free r]
  exact ⟨(g.2 _).1,g.2 r⟩

#print axioms step_integral
#print axioms one_step
end YMCS.Torus.WilsonLoop.Marked
