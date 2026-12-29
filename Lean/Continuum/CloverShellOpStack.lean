import CloverShellOpConcat
/-! Arbitrary finite strings of marked cells and empty intervals. Intervals may have unequal lengths. -/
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

inductive Stack (r : ℕ)
  | mark (f : Probe) (h : block r 2 f)
  | blank (d : ℕ)
  | glue (x y : Stack r)

namespace Stack

def steps : Stack r → ℕ
  | mark _ _ => r
  | blank d => d
  | glue x y => x.steps + 1 + y.steps

def probeAt : Stack r → Probe
  | mark f _ => f
  | blank _ => .empty
  | glue x y => follow x.steps x.probeAt y.probeAt

def count : Stack r → ℕ
  | mark _ _ => 1
  | blank _ => 0
  | glue x y => x.count + y.count

def gaps : Stack r → ℕ
  | mark _ _ => 0
  | blank d => d+1
  | glue x y => x.gaps + y.gaps

def bill (v : Probe → ℝ) : Stack r → ℝ
  | mark f _ => v f
  | blank _ => 1
  | glue x y => bill v x * bill v y

lemma length_total (x : Stack r) :
    x.steps + 1 = x.count * (r+1) + x.gaps := by
  induction x with
  | mark => simp [steps,count,gaps]
  | blank => simp [steps,count,gaps]
  | glue x y a b =>
    simp only [steps,count,gaps,add_mul]
    omega

lemma inside (x : Stack r) : block x.steps 2 x.probeAt := by
  induction x with
  | mark f h => exact h
  | blank => exact fun _ _ _ => rfl
  | glue x y a b => exact follow_block a b

lemma nonneg (x : Stack r) {v : Probe → ℝ} (h : ∀ f, 0 ≤ v f) : 0 ≤ x.bill v := by
  induction x with
  | mark f _ => exact h f
  | blank => exact zero_le_one
  | glue x y a b => exact mul_nonneg a b

lemma scalar (x : Stack r) (c : ℝ) (v : Probe → ℝ) :
    x.bill (fun f => v f * c) = x.bill v * c^x.count := by
  induction x with
  | mark => simp [bill,count]
  | blank => simp [bill,count]
  | glue x y a b => rw [bill,bill,count,pow_add,a,b]; ring

lemma limit (x : Stack r) {u : ι → Probe → ℝ} {v : Probe → ℝ}
    (q : ∀ f, Tendsto (fun j => u j f) F (𝓝 (v f))) :
    Tendsto (fun j => x.bill (u j)) F (𝓝 (x.bill v)) := by
  induction x with
  | mark f _ => exact q f
  | blank => exact tendsto_const_nhds
  | glue x y a b => exact a.mul b

end Stack

end Unpaired

end YMCS.Marked.Shell
end
