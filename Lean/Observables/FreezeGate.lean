import FreezeSew

/-!
# A common spectral expansion for every pair and every separation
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

def ticks (r n s : ℕ) := 2*(r+1)+n+1+2*s

def rawAt (β : ℝ) (l j a b r n : ℕ) (L₀ : Fin m → Input → ℂ) (s : ℕ) (i k : Fin m) :=
  Corner.raw β l j (dim (ticks r n s) a b) (face 2 r s (L₀ k) (L₀ i))

def pairAt (β : ℝ) (l a b r n : ℕ) (L₀ : Fin m → Input → ℂ) (s : ℕ) (i k : Fin m) :=
  atBox β l (face 2 r s (L₀ k) (L₀ i)) a b (ticks r n s)

set_option maxHeartbeats 650000 in
theorem common (v : 0 ≤ β) (l j a b : ℕ)
    (z : ∀ i, Local r 2 (L₀ i)) (u : ∀ i, Continuous (L₀ i)) :
    ∃ V : Cutoff.Panel, Cutoff.Reads V β l a b j ∧
    ∃ W : Fin m → WilsonSlice.Mat V.J, ∀ n s i k,
      trace (V.T ^ (n+1+s) * (W k)ᴴ * V.T ^ s * W i) =
        rawAt β l j a b r n L₀ s i k := by
  let D := seat a b
  obtain ⟨J,g,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,w,⟨T⟩⟩ := choose_gate (Plane.model (N := D) v j h)
  choose U H using fun i => encode (N:=D) (p:=v) (h:=h) T (u i) r
  refine ⟨⟨I,w,inferInstance,T.heat (sides D),T.positive⟩,?_,fun i => (U i)ᴴ,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨m,p,_⟩ := trace_lower v j l (dim (n+1) a b)
    rw [Int.natAbs_natCast,Chart.signedSum,p,Complex.ofReal_re,← p,
      Plane.charged (Chart.height a b q) v j h]
    exact T.trace_powers n
  intro n s i k
  let t := r+s+1+r+1+(n+s)
  have p : 0 < ticks r n s := by unfold ticks;omega
  have e : (dim (ticks r n s) a b 2).val = t+1 :=
    (Chart.height a b p).trans (by unfold ticks t;omega)
  rw [conjTranspose_conjTranspose,show n+1+s=n+s+1 by omega]
  exact sewn (N:=dim (ticks r n s) a b) (p:=v) (h:=h) (G:=T)
    (s:=s) (t:=n+s) e rfl (z k) (z i) (H i) (H k)

#print axioms common

end YMCS.Marked.Corner.Freeze
