import CloverShellOpPlace
/-! Arbitrary non-overlapping time positions read as a single stack. Individual transverse links retain their orientation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def line (x : Fin n → ℕ) (u : Fin n → Probe) : Probe where
  f U := ∏ j, (u j).f (later (x j) U)
  meas := by
    apply Finset.measurable_prod
    intro j _
    exact (u j).meas.comp (by unfold later; fun_prop)
  pos _ := prod_nonneg fun j _ => (u j).pos _
  hi _ := prod_le_one (fun j _ => (u j).pos _) (fun j _ => (u j).hi _)

lemma transverse {e : Axis} (l : e ≠ 2) (x : Fin n → ℕ) {u : Fin n → Probe}
    (w : ∀ j, block r e (u j)) : block r e (line x u) := by
  intro U V a
  simp only [line]
  refine prod_congr rfl fun j _ => ?_
  refine w j (later (x j) U) (later (x j) V) fun z i p q => ?_
  exact a (advance (x j) z) i (by simpa [advance,l] using p) (by simpa [advance,l] using q)

lemma double_later (a b : ℕ) (U : Input) : later a (later b U) = later (b+a) U := by
  funext z
  have e : advance b (advance a z.1) = advance (b+a) z.1 := by
    funext d
    by_cases t : d = 2 <;> simp [advance,t,add_assoc]
  simp only [later,e]

lemma later_zero (U : Input) : later 0 U = U := by
  funext z
  have h : advance 0 z.1 = z.1 := by funext i; simp [advance]
  simp only [later,h]

def moveBy (m : ℕ) (f : Probe) : Probe := f.pull (p:=later m) (by unfold later; fun_prop)

lemma Segment.prefix (a : Segment r s P f n t) (j : ℕ) :
    Segment r (j+s) P (moveBy j f) n t := by
  cases j with
  | zero =>
    have v : moveBy 0 f = f := by apply same; intro U; change f.f (later 0 U) = _; rw [later_zero]
    rwa [v,zero_add]
  | succ j =>
    obtain ⟨x,z,rfl,b⟩ := a
    refine ⟨.glue (.blank j) x,?_,?_,?_⟩
    · simp only [Stack.steps]; omega
    · apply same
      intro U
      exact (one_mul _).symm
    simpa only [Nat.zero_add,zero_add] using RowAt.glue (.blank j) b

end Unpaired

end YMCS.Marked.Shell
end
