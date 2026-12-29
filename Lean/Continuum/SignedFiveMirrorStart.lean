import SignedFiveMirror
/-! The same initial signed density on the two paths. -/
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
theorem start_large (k : ℤ) (h : L ∈ sizes) (r : ℕ) (p : 0 < c) (n j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ (S : Finset (Site q.sides)) (f : Site q.sides → Probe),
      S.card ≤ n → (∀ i ∈ S, block (2*r+1) 2 (f i)) →
      Protected q k r (fractionCut q c) (initialFee r n j) j (inserted S f) := by
  have e := patch_ready k h zero_lt_one (div_pos p (divisor_pos (2*r+1)))
    (show 0 < 2*r+1+1 by omega) (show 0 < 2*r+1 by omega) (quietPower (2*r+1+1) n j)
  filter_upwards [e,arbitrary_tall h (2*r+1+1),(spacing L).eventually
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),(beta_large L).eventually
      (eventually_gt_atTop 1)] with q g b d u S f m₀ y
  exact start_shield (g.response_estimates (by linarith)) d.le (fraction_pos u p) b
    (by rw [div_one]; exact le_rfl) m₀ y


def bareInput (q : Mesh 1) (k : ℤ) := initDensity q k (fun _ : Field q.sides => 1)

lemma bare_int (q : Mesh 1) (k : ℤ) : Integrable (bareInput q k) (prior q.sides) :=
  (integ _ _ measurable_const (fun _ => norm_one.le)).div_const _

lemma marked_initial (q : Mesh 1) (k : ℤ) (X : Comparison.Test q.sides) :
    markedBy (bareInput q k) X = initDensity q k (reader X) := by
  funext U
  simp only [markedBy,bareInput,initDensity,reader,Complex.real_smul,mul_one]
  ring

lemma read_initial (q : Mesh 1) (k : ℤ) (X : Comparison.Test q.sides) :
    inspect (bareInput q k) X = Torus.expectation (beta 1 q.a) k (reader X) := by
  simp only [bareInput,inspect_start,weigh,one_mul]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
