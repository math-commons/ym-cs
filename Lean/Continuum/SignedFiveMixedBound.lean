import SignedFiveSimultaneous
/-! Uniform signed estimate for unequal dense occupied intervals on the original torus. -/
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

open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem Stitched.signed (p : Stitched k q (j+1) r f m d) (b : Fund k q) (u : 0 < s)
    (y : lengthT q = r+1+s) (v : 0 < m) (t : 2*m ≤ lengthT q) :
    readout (beta 1 q.a) k q.sides f ≤ (q.a^j)^m := by
  have g := (beta_pos q).le
  have e := p.total
  have x := le_of_tendsto_of_tendsto (raw_norm_limit g k _ _)
    ((signed_limit g k _).const_mul _) (p.trace_estimate u y)
  have z : tempZ k q (lengthT q) = (Z q.sides (beta 1 q.a) k).re := by
    unfold tempZ heatZ lengthT lengthA lengthB
    rw [identity_dim]
  have l : dim (lengthT q) (lengthA q) (lengthB q) = q.sides := identity_dim _
  rw [l,← z] at x
  refine le_of_mul_le_mul_right (x.trans ?_) (temp_pos k q _)
  exact b.settle _ v (show FitTime q (d+s) by unfold FitTime; unfold lengthT at *; omega)
    (by omega)

lemma pay_dense (p : Fund k q) (z : Echoes k l c w (j+1) q) (b : block r 2 f)
    (h : 4*(r+1) ≤ lengthT q) (y : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (v : DenseIn (echoShape q r (times q r)) r w f t) :
    Stitched k q j r f (r+1) 0 := by
  obtain ⟨i,a,d⟩ := fits_repeat q h
  exact .paid b (prepay p b i d (z _ _ a d _ _ y v))

end YMCS.Marked.Shell.LocalPhase
end
