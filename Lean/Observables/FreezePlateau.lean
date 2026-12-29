import FreezeOuter

/-!
# Macroscopic two-cluster entries are the stationary lattice pairings
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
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

lemma outer_quad (h : Thermodynamic β l m₀ μ) (v : Charted 2 r L₀)
    (g : Comparable φ a₀ b₀ n₀) (k : Comparable φ a₀ b₀ t₀) (z : Fin m → ℂ) :
    Tendsto (fun j => quad (pairAt β l (a₀ j) (b₀ j) r (n₀ j) L₀ (t₀ j)) z) φ
      (𝓝 (quad (endTable β l 2 r L₀) z)) := by
  cases m₀ with
  | zero => exact (Nat.lt_irrefl _ h.rank).elim
  | succ m₀ =>
    have p : ((m₀+1:ℕ):ℝ) ≠ 0 := by positivity
    have u := (scaled_plateau h v g k z).div (heat_limit h (outer g k r)) p
    rw [mul_div_cancel_left₀ _ p] at u
    refine u.congr fun i => ?_
    simp only [Pi.div_apply,scaled,mul_div_cancel_left₀ _ (exp_pos _).ne']

lemma end_symm (h : Thermodynamic β l m₀ μ) (v : Charted d r L₀) (i j : Fin m) :
    conj (endTable β l d r L₀ i j) = endTable β l d r L₀ j i := by
  have a := pair_limit_infinite h (v.within j) (v.within i)
  exact tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp a).congr
    (adjoint h (v.within j) (v.within i))) (pair_limit_infinite h (v.within i) (v.within j))

theorem plateau (h : Thermodynamic β l m₀ μ) (v : With 2 r f) (u : With 2 r g)
    (a : Comparable φ a₀ b₀ n₀) (k : Comparable φ a₀ b₀ t₀) :
    Tendsto (fun j => atBox β l (face 2 r (t₀ j) f g) (a₀ j) (b₀ j)
      (ticks r (n₀ j) (t₀ j))) φ (𝓝 (remoteValue β l 2 r f g)) := by
  have y := two v u
  have p := outer_quad h y a k
  have b := (p ![1,1]).prodMk_nhds ((p ![1,Complex.I]).prodMk_nhds
    ((p ![1,0]).prodMk_nhds (p ![0,1])))
  have c := unpack_cont.continuousAt.tendsto.comp b
  have e := unpack_eq _ (end_symm h y 0 1)
  refine Tendsto.congr' (.of_forall fun j =>
    unpack_eq _ (pair_symm h.nn l (a₀ j) (b₀ j) (n₀ j) (t₀ j) y.2 y.cont 0 1)) ?_
  change Tendsto _ _ (𝓝 (endTable β l 2 r ![g,f] 0 1))
  rw [← e]
  exact c

#print axioms outer_quad
#print axioms end_symm
#print axioms plateau

end YMCS.Marked.Corner.Freeze
