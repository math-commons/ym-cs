import SignedFivePatchReady
/-! Put the smaller lattice's tests at distinct locations of the larger lattice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

def zeroTest : Probe where
  f _ := 0
  meas := measurable_const
  pos _ := le_rfl
  hi _ := zero_le_one

def spread (X : Site M → Site N) (u : Site M → Probe) :=
  Function.extend X u (fun _ => zeroTest)

lemma spread_at (h : Function.Injective X) (u : Site M → Probe) (x : Site M) :
    spread X u (X x) = u x := h.extend_apply _ _ _

lemma spread_signal (h : Function.Injective X) (g : ∀ x, PatchSignal w m t (B₀ x))
    (i : Site N) : PatchSignal w m t (spread X B₀ i) := by
  by_cases a : ∃ x, X x = i
  · obtain ⟨x,rfl⟩ := a
    rw [spread_at h]
    exact g _
  rw [spread,Function.extend_apply' _ _ _ a]
  exact ⟨fun _ _ _ => rfl,fun _ _ e => (e rfl).elim⟩

lemma spread_local (h : Function.Injective X) (g : ∀ x, block r 2 (B₀ x))
    (i : Site N) (a : i ∈ D.image X) : block r 2 (spread X B₀ i) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  rw [spread_at h]
  exact g _

end YMCS.Marked.Shell.LocalPhase
end
