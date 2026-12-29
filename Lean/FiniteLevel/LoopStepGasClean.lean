import LoopStepGasDeriv
/-!
# Intervals clear of occupied slots, including tensors spanning the complement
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

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

variable {ι : Type} {P : ι → Piece E V κ} {s : List ι} {z : ι → ℂ}
variable {A D : Piece E V κ} {I : Finset E} {f : Reading E V}

def Clear (A : Piece E V κ) (I : Finset E) (f : Reading E V) : Prop :=
  ∀ B v, Disjoint B I → A.bracket f B v = 0

theorem Clear.step (c : Clear A I f) (r : Disjoint D.slots I) (x : ℂ) :
    Clear A I (D.step x f) := by
  intro B v u
  rw [← Piece.step_bracket,Piece.step]
  have h : D.act (A.bracket f) B v = 0 := by
    simp [Piece.act,c _ _ (disjoint_union_left.mpr ⟨u,r⟩)]
  simp [c B v u,h]

theorem Clear.external (c : Clear A I f)
    (r : ∀ i ∈ s, z i ≠ 0 → Disjoint (P i).slots I) : Clear A I (pack P z s f) := by
  induction s with
  | nil => exact c
  | cons i s ih =>
    have e := ih (fun j a => r j (List.mem_cons_of_mem _ a))
    rw [pack]
    by_cases y : z i = 0
    · rwa [y,Piece.step_zero]
    exact e.step (r i List.mem_cons_self y) _

theorem pack_step (P : ι → Piece E V κ) (z : ι → ℂ) (s : List ι)
    (f : Reading E V) (A : Piece E V κ) (v : ℂ) :
    pack P z s (A.step v f) = A.step v (pack P z s f) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [pack,pack,ih,Piece.step_comm]

theorem pack_append (P : ι → Piece E V κ) (z : ι → ℂ) (s t : List ι)
    (f : Reading E V) :
    pack P z (s++t) f = pack P z s (pack P z t f) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.cons_append,pack,ih,pack]

theorem pack_pair (P : ι → Piece E V κ) (z : ι → ℂ) (s t : List ι)
    (f : Reading E V) :
    pack P z s (pack P z t f) = pack P z t (pack P z s f) := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [pack,ih,pack_step]

theorem pack_cons_delete (P : ι → Piece E V κ) (z : ι → ℂ) (s t : List ι)
    (i : ι) (f : Reading E V) :
    pack P z (s++i::t) f =
      Complex.exp (-(z i*(P i).scalar)) • pack P z (s++t) f +
        z i • (P i).act (pack P z (s++i::t) f) := by
  rw [pack_append,pack,pack_step,← pack_append]
  exact Piece.delete _ _ _

end Gas

end Step

#print axioms Step.Gas.Clear.step
#print axioms Step.Gas.Clear.external
#print axioms Step.Gas.pack_append
#print axioms Step.Gas.pack_step
#print axioms Step.Gas.pack_pair
#print axioms Step.Gas.pack_cons_delete

end YMCS.Torus.WilsonLoop.Time
