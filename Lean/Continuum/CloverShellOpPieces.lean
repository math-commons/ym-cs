import CloverShellOpHot
/-! Each shifted signed clover is a finite sum of admissible occupied tests, including the constant centering summand. -/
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

abbrev Choices (β : ℝ) := (Fin ⌈β⌉₊ ⊕ Fin ⌈β⌉₊) ⊕ Unit

def pick (β : ℝ) (p : Label) : Choices β → Probe
  | .inl (.inl j) => band β p 1 j
  | .inl (.inr j) => band β p (-1) j
  | .inr _ => .empty

def weightAt (c : ℂ) : Choices β → ℂ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr _ => -c

def heightAt : Choices β → ℝ
  | .inl (.inl j) => (j.val:ℝ)
  | .inl (.inr j) => (j.val:ℝ)
  | .inr _ => 0

def GoodCell (β : ℝ) (i : ℕ) (f : Probe) (t : ℝ) :=
  (∀ d, block 7 d f) ∧ active β i f 1 t

lemma good_pick (g : 0 < β) (p : Label) (h : 0 < i) (a : Choices β) :
    GoodCell β i (pick β p a) (heightAt a) := by
  rcases a with (j|j)|u
  · exact ⟨band_block _ _ _ _,rfl,band_hot g _ (by norm_num) _ h⟩
  · exact ⟨band_block _ _ _ _,rfl,band_hot g _ (by norm_num) _ h⟩
  exact ⟨fun _ _ _ _ => rfl,rfl,0,fun U _ => by rw [heightAt,zero_div]; exact local_nn _ U⟩

def placed (x : Site N) (f : Probe) (U : Field N) :=
  sample N f (slide (x-pivot N) U)

lemma placed_cont (x : Site N) (p : Label) (a : Choices β) :
    Continuous (placed x (pick β p a)) := by
  have u : Continuous (slide (x-pivot N)) := by unfold slide; fun_prop
  rcases a with (j|j)|b
  · exact (sample_cont _ _ _ _ _).comp u
  · exact (sample_cont _ _ _ _ _).comp u
  exact continuous_const (X:=Field N) (y:=((1:ℝ):ℂ))

end Unpaired

end YMCS.Marked.Shell
end
