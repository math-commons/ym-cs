import SignedFiveMirrorStart
/-! Every bounded family of initial local probes can be placed on both paths. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

lemma hit_insert (b : ∀ x, Sensitive x r (Y x)) (S : Finset (Site N)) :
    reader (hit Y S) =
      inserted (S.image (placeAt r)) (spread (placeAt r) (fun x => siteMask (b x))) := by
  funext U
  rw [reader,inserted,spread_prod (place_inj N r)]
  simp only [gathered,site_exact,hit]

theorem mirror_grid (k : ℤ) (h : L ∈ sizes) (r : ℕ) (p : 0 < c) (n j : ℕ) :
    ∀ᶠ q in approach thermalNode L, Mirror q r (fractionCut q c) (initialFee r n j) n j
      (bareInput q k) (bareInput q k) := by
  filter_upwards [start_large k h r p n j] with q z S Y a b
  rw [marked_initial,read_initial,hit_insert b]
  exact z _ _ (card_image_le.trans a) (spread_local (place_inj _ _)
    (fun x => mask_local (b x).boxed 0 2))

end YMCS.Marked.Shell.LocalPhase
end
