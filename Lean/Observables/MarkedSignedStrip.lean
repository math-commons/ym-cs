import MarkedClosed

/-!
# Finite positive representation of all longer signed lengths with a uniform tail
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Dominance
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

open Freeze
open Five.Exterior.Counts (RangeCost stretch distanceRate excessAt toll slope diag)
variable {M E : ℝ} {t₂ : ℕ}

open Five.Exterior.Counts (excess_line excess_rotate stretch_pos toll_nn toll_succ toll_zero)
variable {J₀ : ℕ}

open Five.Exterior.Counts (discarded split_heat retained_range size_hi)

open Clover (mirrorSite pointwise)

variable {j₀ s₀ s₁ t₀' : ℕ}

variable {c₂ : Fin k₀ → ℝ}

variable {V₀ : Ultrafilter ι} {p₁ p₂ : ι → ℕ → ℝ} {u₁ u₂ : ℕ → ℝ}
variable {v₀ : ι → Fin k₀ → ℝ}

lemma signed_list (p : 0 ≤ β) (l a b : ℕ)
    (z : ∀ i, Local r 2 (L₀ i)) (u : ∀ i, Continuous (L₀ i))
    (n d : ℕ) (c : Fin m → ℂ) :
    ∃ v, Approximates d (unitWeight (bareList l β a b))
      (fun t => scaled β l a b r (n+t) L₀ 0 c) v := by
  obtain ⟨Y,W₁,y⟩ := represent p l a b z u
  apply close_series (V₀:=Ultrafilter.of atTop)
    (p₁:=fun j => unitWeight (Cutoff.raw (Y j)))
    (p₂:=fun j t => sequence Y W₁ r (n+t) 0 j c)
  · exact fun j => panel_list Y W₁ r n j d c
  · exact fun i => (y.1 i).mono_left (Ultrafilter.of_le _)
  · exact fun t => (y.limit _ _ _).mono_left (Ultrafilter.of_le _)

theorem Squared.list (h : Squared r f) (p : 0 ≤ β) (l a b d : ℕ)
    (e : 2*(r+1) < n) :
    ∃ v, Approximates d (unitWeight (bareList l β a b))
      (fun t => reads β l f a b (n+t)) v := by
  obtain ⟨g,u,y⟩ := h 2
  rw [y]
  have c (t) : Freeze.ticks r (n-(2*(r+1)+1)+t) 0 = n+t := by
    unfold Freeze.ticks
    omega
  have w := signed_list (L₀:=fun _ : Fin 1 => g) (r:=r) p l a b
    (fun _ => u.2) (fun _ => u.1.cont) (n-(2*(r+1)+1)) d (fun _ => 1)
  simpa only [scaled_read,c] using w

#print axioms signed_list
#print axioms Squared.list

end YMCS.Marked.Corner.Dominance
