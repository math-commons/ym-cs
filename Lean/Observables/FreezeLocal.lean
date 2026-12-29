import FreezeAdjoint

/-!
# A common thermodynamic functional on local links for all coordinate cuts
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

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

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

structure Supported (f : Input → ℂ) : Prop where
  cont : Continuous f
  loc : ∃ r : ℕ, ∀ d, Local r d f

def law (β : ℝ) (l : ℕ) (f : Input → ℂ) :=
  limUnder atTop (cubeRead β l f)

theorem Supported.converges (v : Supported f) (h : Thermodynamic β l m₀ μ)
    (a : Comparable φ a₀ b₀ t₀) :
    Tendsto (fun i => atBox β l f (a₀ i) (b₀ i) (t₀ i)) φ (𝓝 (law β l f)) := by
  obtain ⟨_,i⟩ := v.loc
  obtain ⟨x,z⟩ := local_limit h i v.cont
  have w : Tendsto (cubeRead β l f) atTop (𝓝 x) := z.converges h.rate cubes
  rw [law,w.limUnder_eq]
  exact z.converges h.rate a

lemma Supported.mul (a : Supported f) (b : Supported g) : Supported (f*g) := by
  obtain ⟨t,y⟩ := a.loc
  obtain ⟨u,z⟩ := b.loc
  refine ⟨a.cont.mul b.cont,max t u,fun d U V p => ?_⟩
  exact congrArg₂ (· * ·) ((y d).widen (le_max_left t u) U V p)
    ((z d).widen (le_max_right t u) U V p)

lemma Supported.push (v : Supported f) (d : Axis) (s : ℕ) : Supported (Freeze.push d s f) := by
  obtain ⟨t,y⟩ := v.loc
  refine ⟨v.cont.comp (f:=fun U : Input => fun z : Chart.Index × Axis =>
    U (row d s z.1,z.2)) (continuous_pi fun _ => continuous_apply _),s+t,?_⟩
  intro e U V a
  apply y e
  intro x i p q
  apply a
  · simp only [row];split <;> omega
  intro j
  have := q j
  simp only [row];split <;> omega

lemma Supported.back (v : Supported f) (d : Axis) (r : ℕ) : Supported (Freeze.back d r f) := by
  obtain ⟨t,y⟩ := v.loc
  refine ⟨Complex.continuous_conj.comp (v.cont.comp (end_cont r r d)),r+t+1,?_⟩
  intro e U V a
  refine congrArg conj (y e _ _ ?_)
  intro x i p _
  have b : endRow r r d x i e < r+t+1 := by unfold endRow;split <;> omega
  simp only [endView,a _ _ b.le (fun _ => b)]

lemma Supported.face (v : Supported f) (w : Supported g) (d : Axis) (r s : ℕ) :
    Supported (Freeze.face d r s f g) := (v.push d _).mul (w.back d _)

#print axioms Supported.converges
#print axioms Supported.mul
#print axioms Supported.push
#print axioms Supported.back
#print axioms Supported.face

end YMCS.Marked.Corner.Freeze
