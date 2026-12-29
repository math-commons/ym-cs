import SignedFivePlaceProbes
/-! Evaluate products on a family of translated fine patches and combine them with the insertions. -/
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

def gathered (X : Site M → Site N) (D : Finset (Site M)) (u : Site M → Probe) (U : Field N) :=
  ∏ x ∈ D, (u x).f (input (slide (X x) U))

def bypass (X : Site M → Site N) (D : Finset (Site M)) (u : Site M → Probe) (U : Field N) :=
  ∏ x ∈ D, (1 - (u x).f (input (slide (X x) U)))

lemma spread_prod (h : Function.Injective X) (D : Finset (Site M)) (u : Site M → Probe)
    (U : Field N) : siteProd (D.image X) (spread X u) U = gathered X D u U := by
  rw [siteProd,prod_image h.injOn]
  exact prod_congr rfl fun i _ => by rw [spread_at h]

lemma spread_pass (h : Function.Injective X) (D : Finset (Site M)) (u : Site M → Probe)
    (U : Field N) :
    (gate (examine (spread X u)) ∅ (D.image X)).w U = bypass X D u U := by
  simp only [gate,pass,hit,prod_empty,one_mul,Comparison.Test.rest,examine]
  rw [prod_image h.injOn]
  exact prod_congr rfl fun i _ => by rw [spread_at h]

lemma both_local {u₂ : Site N → Probe}
    (g : ∀ i ∈ S, block r 2 (u₁ i)) (h : ∀ i ∈ E, block r 2 (u₂ i))
    (i : Site N) : block r 2 (jointSite S E u₁ u₂ i) := by
  intro U V e
  simp only [jointSite]
  congr 1
  · split
    next a => rw [g i a U V e]
    rfl
  split
  next a => rw [h i a U V e]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
