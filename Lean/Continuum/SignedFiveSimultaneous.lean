import SignedFiveMixedStack
/-! A common approximation index suffices for every marked interval in a fixed finite product. -/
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

theorem Stitched.simultaneous (p : Stitched k q j r f m d) :
    ∀ᶠ z : ℕ in atTop, ∀ (Y : Heat) (V : ℕ → Probe → Mat Y.J), jointAtOrder k q z Y V →
      ∀ (A : Mat Y.J) (h : ℝ) (n : ℕ), Reserved (frame Y.positive) A h n →
        Reserved (frame Y.positive) (A * V r f) (h*(perSlice k q j)^m) (n+d) := by
  induction p with
  | paid b w =>
    filter_upwards [w] with z u Y V a A h n t
    exact (t.mark _).enlarge (mul_le_mul_of_nonneg_left (u Y V a) t.1)
  | clear g =>
    exact Eventually.of_forall fun z Y V a A h n t => by
      rw [a.1.empty,pow_zero,mul_one]
      exact t.waiting _
  | @glue r s f g m u d b x y l v =>
    filter_upwards [l,v] with z c o Y V a A h n t
    rw [a.1.pair x.locality y.locality,← Matrix.mul_assoc,pow_add,
      mul_comm ((perSlice k q j)^m),← mul_assoc,Nat.add_comm d b,← Nat.add_assoc]
    exact c Y V a _ _ _ (o Y V a A h n t)

theorem Stitched.trace_estimate (p : Stitched k q j r f m d) (u : 0 < s)
    (y : lengthT q = r+1+s) :
    ∀ᶠ z : ℕ in atTop, ‖rawZ (beta 1 q.a) k.natAbs z (dim (lengthT q) (lengthA q)
      (lengthB q)) f‖ ≤ perSlice k q j ^ m *
      Chart.signedSum (beta 1 q.a) k.natAbs z (dim (d+s) (lengthA q) (lengthB q)) := by
  filter_upwards [p.simultaneous] with z w
  obtain ⟨Y,V,h⟩ := joint_exists (beta_pos q).le k.natAbs z (lengthA q) (lengthB q)
  have a := w Y V h 1 1 0 (reserve_one _)
  rw [Matrix.one_mul,one_mul,zero_add] at a
  have v := (a.waiting s).finish
  have b := (h.2.2 r f p.locality).1 (lengthT q) (by omega)
  rw [show lengthT q-(r+1) = s by omega] at b
  rw [b,h.2.1 _ (by omega),Complex.ofReal_re] at v
  exact v

end YMCS.Marked.Shell.LocalPhase
end
