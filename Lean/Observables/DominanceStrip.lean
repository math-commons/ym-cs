import DominancePower

/-!
# The ground normalized reflected insertion decreases with the time period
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

def double (r : ℕ) (d : Axis) (f : Input → ℂ) := face d r 0 f f

def reads (β : ℝ) (l : ℕ) (f : Input → ℂ) (a b t : ℕ) :=
  exp (Lattice.error β l t a b) * (atBox β l f a b t).re

lemma scaled_read (β : ℝ) (l a b n r : ℕ) (f : Input → ℂ) :
    scaled β l a b r n (fun _ : Fin 1 => f) 0 (fun _ => 1) =
    reads β l (double r 2 f) a b (ticks r n 0) := by
  simp only [Freeze.scaled,reads,quad,Fin.sum_univ_one,map_one,one_mul,pairAt,double]

lemma double_read (p : 0 ≤ β) (l a b : ℕ) (h : With 2 r f)
    (e : 2*(r+1) < t) :
    0 ≤ reads β l (double r 2 f) a b t ∧
    ∀ s, t ≤ s → reads β l (double r 2 f) a b s ≤ reads β l (double r 2 f) a b t := by
  let N := fun t => t - (2*(r+1)+1)
  have k (u) (v : t ≤ u) : ticks r (N u) 0 = u := by unfold Freeze.ticks N;omega
  obtain ⟨Y,W₁,y⟩ := represent (L₀:=fun _ : Fin 1 => f) (r:=r) p l a b
    (fun _ => h.2) (fun _ => h.1.cont)
  constructor
  · have x := y.nn (N t) 0 (fun _ => 1)
    rwa [scaled_read,k t le_rfl] at x
  intro s b₀
  have z := scaled_anti (L₀:=fun _ : Fin 1 => f) (r:=r) p l a b
    (fun _ => h.2) (fun _ => h.1.cont) (fun _ => 1) (Nat.sub_le_sub_right b₀ (2*(r+1)+1))
  rw [scaled_read,scaled_read] at z
  change reads β l (double r 2 f) a b (ticks r (N s) 0) ≤
      reads β l (double r 2 f) a b (ticks r (N t) 0) at z
  rwa [k s b₀,k t le_rfl] at z

#print axioms scaled_read
#print axioms double_read

end YMCS.Marked.Corner.Dominance
