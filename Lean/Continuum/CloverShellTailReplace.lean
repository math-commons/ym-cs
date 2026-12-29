import CloverShellTailCenter
/-! The comparison tends to zero on moving grids for every configuration, including repeated times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

variable {O : ι → Observation 1 n}

set_option maxHeartbeats 900000 in
theorem Resolves.replace {H : Reading} (u : Resolves (fun i => (O i).grid) G k H)
    (w : L ∈ sizes) (x : Tendsto (fun i => (O i).grid) G (approach thermalNode L))
    (P : Fin n → Label) :
    Tendsto (fun i => expectation (beta 1 (O i).grid.a) k
      (blockWord H (O i).grid P (O i).node) - localRead k P (O i)) G (𝓝 0) := by
  let v := fun i j => offsetMean H k (O i).grid (P j) ((O i).node j)
  have r (j) : Rapid (fun i => (O i).grid) G (fun i => v i j) := by
    apply Rapid.dimension
    intro b
    filter_upwards [u.raw w x (fun _ => P j) (fun i => (O i).node j) b] with i a
    rwa [norm_sub_rev]
  let B := fun i (s : Finset (Fin n)) => localRead k (P ∘ slots s) (subObs (O i) (slots s))
  have d (s : Finset (Fin n)) : ∀ᶠ i in G, (O i).grid.a^(4*s.card) * ‖B i s‖ ≤ 1 := by
    by_cases h : s.card = 0
    · have z : s = ∅ := card_eq_zero.mp h
      subst s
      exact Eventually.of_forall fun i => by
        rw [show B i ∅ = 1 from local_empty k _ _]
        simp
    have hs : 0 < Fintype.card ↥s := by simpa only [Fintype.card_coe] using Nat.pos_of_ne_zero h
    rw [← Fintype.card_coe s]
    exact (old_means k w hs x (R₂:=fun i => (O i).grid)
      (Eventually.of_forall fun _ => le_rfl)).mono fun i t =>
        t.2 (P ∘ slots s) (subObs (O i) (slots s)) rfl
  have z := center_sum x r d
  refine z.congr fun i => ?_
  rw [change_centers H k]
  have a : B i univ = localRead k P (O i) := by
    unfold B localRead prodMean
    apply congrArg (expectation _ _)
    funext U
    exact (slots_prod univ (fun j => localQ (O i).grid.a (beta 1 (O i).grid.a) k
      (P j) ((O i).node j) U)).symm
  rw [a]

end MarkFlow

end YMCS.Marked.Shell
end
