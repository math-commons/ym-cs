import SignedFiveClusterRate
import SignedFivePriceAll
/-! Per-cell powers, uniform in all subsets through positive linear order. -/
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

def Certified (N : Shape) (r : ℕ) (t : ℝ) (x : ι → Index) (u : ι → Probe) :=
  ∀ i : ℕ, 0 < i → CellFamily N r i t x u

lemma log_payment (L : Period) (p : 0 < l) (y : 0 < c) (B : ℝ) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ t : ℝ, c * MarkFlow.radius (beta 1 q.a/l) ≤ t →
        exp (B-beta 1 q.a*t/16) ≤ q.a^j := by
  filter_upwards [(large_beta (r:=id) (spacing L)).eventually
    (price_drop p y (show 0 < 1 by decide) B j)] with q b t v
  have x : 4/beta 1 q.a = q.a := by
    have g := q.pos
    rw [beta,mul_one]
    field_simp
  have z := b t v
  simp only [jointPrice,Nat.cast_one,one_mul,div_one,pow_one,id_eq,x] at z
  exact (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 4)).trans z

def Orders (k : ℤ) (r : ℕ) (c l : ℝ) (j n : ℕ) (q : Mesh 1) :=
  ∀ (ι : Type) (x : ι → Index) (u : ι → Probe) (t : ℝ), c * MarkFlow.radius (beta 1 q.a/l) ≤ t →
    Certified q.sides r t x u → ∀ S : Finset ι, S.Nonempty → S.card ≤ n →
      readout (beta 1 q.a) k q.sides (cluster (radius r) x u S) ≤ (q.a^j)^S.card

theorem all_orders (k : ℤ) (h : L ∈ sizes) (r : ℕ) (p : 0 < l) (y : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      Orders k r c l j (blocks δ q) q := by
  obtain ⟨δ,B,a,_,w⟩ := linear_grid k h r
  refine ⟨δ,a,fun j => ?_⟩
  filter_upwards [w,log_payment L p y B j] with q u v I x z t e g S b d
  exact (u.cluster_bound (g _ (blocks_pos δ q)) S b d).trans
    (pow_le_pow_left₀ (exp_pos _).le (v t e) _)

end YMCS.Marked.Shell.LocalPhase
end
