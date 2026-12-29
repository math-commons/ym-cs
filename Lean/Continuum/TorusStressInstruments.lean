import TorusStressObservable
/-! Both the signed partition test and the aligned history test read the same scalar observable. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow
open Real

def cutFilter (x y t : ℝ) := approach (thermalNode (R:=1)) (cell t x y)

def unitFilter (_ : ℝ) := approach (thermalNode (R:=1)) (cell 1 1 1)

def slice (P : Period → ℝ) (x y : ℝ) := fun t => rect P t x y

def byBlocks (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ x y : ℝ) :=
  fun t => alignedSignal k o p θ t x y

lemma cut_reads (f : Replicas.Profile k P) (r : 0 < x) (s : 0 < y) :
    Reads (cutFilter x y) (fun _ => cutSignal k) (slice P x y) :=
  ⟨fun _ p => thermal_samples one_pos _ (cell_live p r s),fun _ p => cut_limit f p r s⟩

lemma blocks_read (f : Replicas.Profile k P) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (b : θ < 1) (r : 0 < x) (s : 0 < y) :
    Reads unitFilter (byBlocks k o p θ x y) (slice P x y) :=
  ⟨fun _ _ => thermal_samples one_pos _ (cell_live one_pos one_pos one_pos),
    fun _ i => aligned_limit f p u a b i r s _⟩

theorem physical_equivalence (k : ℤ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (b : θ < 1) (r : 0 < x) (s : 0 < y) :
    (∀ t, 0 < t → (PositiveAt (cutFilter x y) (fun _ => cutSignal k) t ↔
      PositiveAt unitFilter (byBlocks k o p θ x y) t)) ∧
    (∀ μ, SparseBound (cutFilter x y) (fun _ => cutSignal k) μ ↔
      SparseBound unitFilter (byBlocks k o p θ x y) μ) := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨X,q⟩ := h.trace.lists r s
  have g := cut_reads f r s
  have w := blocks_read f p u a b r s
  exact ⟨fun _ i => (g.excited q i).trans (w.excited q i).symm,
    fun _ => (g.bound q).trans (w.bound q).symm⟩

end YMCS.Marked.Stress
end
