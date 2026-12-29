import SignedFivePrefixControl
/-! All meshes carry a real history with no padding of misaligned sides. -/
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

structure CoreRoute (o : ℕ+) (τ : ℝ) (q : Mesh 1) (d : ℕ) where
  output : Shape
  chain : Channel q.sides output
  valid : March o τ q d chain

def chooseRoute (p : 0 < τ) (a : HasBlocks o q d) : CoreRoute o τ q d :=
  let e := blocks_fit a
  let h := march_possible p e.choose_spec
  ⟨e.choose,h.choose,h.choose_spec⟩

def routeFor (o : ℕ+) (p : 0 < τ) (cap : Mesh 1 → ℕ) (q : Mesh 1) :=
  chooseRoute p (actual_fits o τ cap q)

def selectRoute (o : ℕ+) (p : 0 < τ) (cap : Mesh 1 → ℕ) : Selection :=
  fun q => finalTest (routeFor o p cap q).chain

theorem reliable_route (o : ℕ+) (p : 0 < τ) (b : Unlimited cap) (k : ℤ) :
    Reliable k (selectRoute o p cap) := by
  intro L h n j
  filter_upwards [prefix_control o p h b k n j] with q a
  exact a _ (actual_le _ _ _ _) _ _ (routeFor o p cap q).valid

lemma route_value (o : ℕ+) (p : 0 < τ) (cap : Mesh 1 → ℕ) (q : Mesh 1) (k : ℤ)
    (F : Field q.sides → ℂ) (h : Integrable (initDensity q k F) (prior q.sides)) :
    weigh (beta 1 q.a) k (selectRoute o p cap q) F =
      ∫ V, (routeFor o p cap q).chain.send (initDensity q k F) V
        ∂prior (routeFor o p cap q).output :=
  (return_weigh _ h).symm

end YMCS.Marked.Shell.LocalPhase
end
