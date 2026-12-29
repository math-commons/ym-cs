import SignedFiveEchoSize
import SignedFiveWitnesses
/-! Each occupied time slice earns an arbitrary power of the spacing inside a dense slab. -/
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

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

variable {P : Mesh 1 → Prop} {K : ℝ}

variable {α : Type} [Fintype α] {w : ℕ} {u : α → Index}

def echoShape (q : Mesh 1) (r i : ℕ) :=
  dim (span r i) (q.sides 0).val (q.sides 1).val

def DenseIn (N : Shape) (r w : ℕ) (f : Probe) (t : ℝ) :=
  ∃ n : ℕ, ∃ u : Fin n → Index, r+1 ≤ w*n ∧ Witness N r f t u

lemma many_copies (v : 0 < w) (a : L 2/2 < lengths q 2)
    (b : FitTime q (span r i)) (z : r+1 ≤ w*n) :
    L 2/(32*w) * beta 1 q.a ≤ ((n*i:ℕ):ℝ) := by
  have y := time_large q a b
  have e : (span r i:ℝ) ≤ 2*w*((n*i:ℕ):ℝ) := by
    have g := Nat.mul_le_mul_left (2*i) z
    rw [span]
    exact_mod_cast (g.trans_eq (by ring : 2*i*(w*n) = 2*w*(n*i)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 32*w)]
  linarith only [y,e]

def Echoes (k : ℤ) (l c : ℝ) (w j : ℕ) (q : Mesh 1) :=
  ∀ r i : ℕ, 2 ≤ span r i → FitTime q (span r i) →
    ∀ (f : Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      DenseIn (echoShape q r i) r w f t →
        readout (beta 1 q.a) k (echoShape q r i) (expand r 2 i f) ≤ (q.a^j)^(span r i)

theorem echoes (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (v : 0 < w) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Echoes k l c w j q := by
  have z : 0 < L 2/(32*w) := div_pos (h 2) (by positivity)
  filter_upwards [middle h,steady_time h (fun _ b => crowded k b p y z (h 2) j)]
    with q s b r i a e f t g o
  obtain ⟨n,u,x,v₀⟩ := o
  have d : span r i ≤ (echoShape q r i 2).val := le_max_right _ _
  obtain ⟨S,m,y₀⟩ := v₀.copies d
  rw [Fintype.card_fin] at m
  have u₀ : L 2/(32*w) * beta 1 q.a ≤ S.card := by
    rw [m]
    exact many_copies v (s 2).1 e x
  let Q := adjusted q (span r i) a
  refine (reading_cost Q k (expand r 2 i f)).trans ?_
  exact b _ a e S u₀ _ _ g y₀ _ (time_small q h (s 2).2 e)

end YMCS.Marked.Shell.LocalPhase
end
