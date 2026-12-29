import SignedFiveLastOrder
/-! Choose one depth for both the signed expectations and the pure last term. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

variable {X₀ : ι → Comparison.Test N} {T : Field N → ℂ} {Z₀ : ℂ}

lemma Orders.down (u : Orders k r c l j n q) (g : d ≤ n) : Orders k r c l j d q :=
  fun _ x v t w e A a s => u _ x v t w e A a (s.trans g)

theorem through_depth (k : ℤ) (h : L ∈ sizes) (r : ℕ) (p : 0 < l) (y : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) (x : ι → Index) (u : ι → Probe) (t : ℝ),
        c * MarkFlow.radius (beta 1 q.a/l) ≤ t → Certified q.sides r t x u →
          Truncated (cellLaw q k r x u) (blocks δ q) 1 (q.a^j) := by
  obtain ⟨δ,a,v⟩ := all_orders k h r p y
  obtain ⟨δ',b,w⟩ := all_orders 0 h r p y
  have g := lt_min a b
  refine ⟨_,g,fun j => ?_⟩
  filter_upwards [v j,w (2*(j+1)),debt_paid k h g] with q s f t I x u z l₀ e
  exact apply_sieve (s.down (blocks_inc (min_le_left _ _) _))
    (f.down (blocks_inc (min_le_right _ _) _)) t (blocks_pos _ q) l₀ e

end YMCS.Marked.Shell.LocalPhase
end
