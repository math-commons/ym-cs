import CloverShellSubEstimate
/-! Support under translations on the periodic site group, also for arbitrary regions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}

def spreadSites (A : Finset (Site N)) (S : Set (Site N)) :=
  {z | ∃ v ∈ A, ∃ x ∈ S, x+v = z}

lemma slide_set (T : Set (Site N)) (v : Site N) (U V : Field N) :
    slide v (refresh T U V) = refresh ((fun x => x+v) ⁻¹' T) (slide v U) (slide v V) := by
  funext a
  simp only [slide,refresh,Set.mem_preimage]
  rfl

lemma push_detached (b : Detached T f) (q : ∀ x ∈ S, x-v ∈ T) : Detached S (push v f) := by
  have e : (fun x => x+v) ⁻¹' S ⊆ T := fun x h => by simpa using q (x+v) h
  intro U V
  rw [push,slide_set,nested e b]
  rfl

lemma window_detached (b : Detached Sᶜ f) :
    Detached (spreadSites A S)ᶜ (windowSum A f) := by
  intro U V
  refine sum_congr rfl fun v h => push_detached b (v:=v) (S:=(spreadSites A S)ᶜ) ?_ U V
  intro x hx q
  exact hx ⟨v,h,x-v,q,sub_add_cancel _ _⟩

lemma push_back (v : Site N) (U : Field N) :
    slide v (slide (-v) U) = U := by
  funext z
  change U (z.1 + v + -v,z.2) = U z
  rw [add_neg_cancel_right]

end YMCS.Marked.Shell
end
