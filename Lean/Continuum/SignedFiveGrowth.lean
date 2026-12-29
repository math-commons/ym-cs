import SignedFiveDiagonal
/-! A slow ceiling and the two physical centering conventions. -/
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
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

open MarkFlow
variable {T : Field (Cells.fine l M) → ℂ} {D : Window l M}

def ceilingAt (q : Mesh 1) := ⌊Real.log (beta 1 q.a)⌋₊

lemma ceiling_grows (L : Period) : Tendsto ceilingAt (approach thermalNode L) atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [(Real.tendsto_log_atTop.comp (large_beta (r:=id) (spacing L))).eventually
    (eventually_ge_atTop (j:ℝ))] with q v
  exact Nat.le_floor v

def NaturalChoice (k : ℤ) (q : Mesh 1) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site N) :=
  ∀ i, d i = Torus.center (beta 1 q.a) k q.ref (a i) ∨
    d i = target (beta 1 q.a) k (a i) (z i)

lemma centers_fit (k : ℤ) (h : L ∈ sizes) (n : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ N : Shape, q.sides = N →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site N), NaturalChoice k q d a z →
        ∀ i, ‖d i‖ ≤ beta 1 q.a := by
  obtain ⟨H,_,t⟩ := signed_centers k h
  filter_upwards [center_max k L,t,(large_beta (r:=id) (spacing L)).eventually
    (eventually_ge_atTop H)] with q y v w N e d a z b i
  subst N
  rcases b i with u|u
  · rw [u]
    exact y _
  rw [u]
  exact (v _ _).trans w

theorem actual_degrees (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) :
    ∃ v : Mesh 1 → ℕ, Tendsto v (approach thermalNode L) atTop ∧ (∀ q, v q ≤ ceilingAt q) ∧
      ∀ n j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
        ∀ M : Shape, q.sides = Cells.fine l M →
          ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)),
            NaturalChoice k q d a z → ∀ (D : Window l M) (b : 0 ≤ cooling l q / τ),
              ‖discarded D τ k q b d a z - stillDue (v q) D τ k q d a z‖ ≤ q.a^(j+1) := by
  obtain ⟨v,t,y,u⟩ := advancing k h l p (ceiling_grows L)
  refine ⟨v,t,y,fun n j => ?_⟩
  filter_upwards [u n j,centers_fit k h n] with q w f M e d a z b
  exact w M e d a z (f _ e _ _ _ b)

end YMCS.Marked.Shell.LocalPhase
end
