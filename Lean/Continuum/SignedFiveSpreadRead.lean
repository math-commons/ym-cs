import SignedFiveSpreadProd
/-! The signed readout with mandatory weights, optional exclusions and additional observations. -/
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

def combinedAt (q : Mesh 1) (k : ℤ) (X : Site M → Site q.sides)
    (D H : Finset (Site M)) (u v : Site M → Probe)
    (E : Finset (Site q.sides)) (f : Site q.sides → Probe) :=
  Torus.expectation (beta 1 q.a) k (fun U =>
    inserted E f U * ((gathered X D v U * bypass X H u U:ℝ):ℂ))

lemma spread_read (q : Mesh 1) (k : ℤ) {X : Site M → Site q.sides} (h : Function.Injective X)
    (D H : Finset (Site M)) (u v : Site M → Probe)
    (E : Finset (Site q.sides)) (f : Site q.sides → Probe) :
    accompanied q k (spread X u) (jointSite E (D.image X) f (spread X v)) (E ∪ D.image X)
      ∅ (H.image X) = combinedAt q k X D H u v E f := by
  simp only [accompanied,sieveLaw,tally,spread_pass h,inserted,joint_prod,
    spread_prod h,Complex.real_smul,Complex.ofReal_mul,combinedAt,Torus.expectation]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  ring

lemma combined_empty (q : Mesh 1) (k : ℤ) (X : Site M → Site q.sides)
    (u v : Site M → Probe) (E : Finset (Site q.sides)) (f : Site q.sides → Probe) :
    combinedAt q k X ∅ ∅ u v E f = Torus.expectation (beta 1 q.a) k (inserted E f) := by
  simp [combinedAt,gathered,bypass]

end YMCS.Marked.Shell.LocalPhase
end
