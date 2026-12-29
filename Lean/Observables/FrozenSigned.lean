import FrozenGate

/-!
# The exact ground normalization of the three signed tables
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.FrozenRank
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


open Freeze
open Quantize (Fits Pairs Table)
open CrossTrace (Grid)
open Stress (bareList)
open Five.Exterior.Slab.AlongTime
variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}
variable {L₀ : Fin m → Input → ℂ} {i₀ : Fin m}

variable {T : WilsonSlice.Mat I} {W : Fin m → WilsonSlice.Mat I}

theorem actual (v : 0 ≤ β) (l : ℕ) (y : Charted 2 r L₀)
    (u : L₀ i₀ = fun _ => 1) (p₀ : 0 < n) :
    FitsAll i₀ (triplet r n L₀ (marked β l)) := by
  let E := fun j => triplet r n L₀ (Corner.raw β l j)
  exact Fits.limit (L:=atTop (α:=ℕ))
    (P':=fun j => (E j).1) (Q':=fun j => (E j).2.1) (D':=fun j => (E j).2.2)
    (fun i k => marked_limit v _ _ (face_cont (y.cont i) (y.cont k) _ _ _))
    (fun i k => marked_limit v _ _ (face_cont (y.cont k) (y.cont i) _ _ _))
    (fun i k => marked_limit v _ _ (face_cont (retained y i).1.cont (retained y k).1.cont _ _ _))
    (.of_forall fun j => polynomial v l j y u p₀)

def priceAt (β : ℝ) (l a t : ℕ) := exp (Lattice.error β l t a a)

lemma ground (v : 0 ≤ β) (l a t : ℕ) (f : Input → ℂ) :
    (((bareList l β a a 0 ^ a)⁻¹ ^ t : ℝ):ℂ) * marked β l (dim (t*a) a a) f =
      (priceAt β l a (t*a):ℂ) * atBox β l f a a (t*a) := by
  rw [priceAt,Freeze.price v,marked_eq v,atBox,← mul_assoc,← Complex.ofReal_mul,
    inv_pow,← pow_mul,mul_comm a t,inv_mul_eq_div]

def front (β : ℝ) (l r n : ℕ) (L₀ : Fin m → Input → ℂ) : Grid m :=
  fun i k => let a := unit r n
             atBox β l (face 2 r 0 (L₀ i) (L₀ k)) a a (4*a)

def rear (β : ℝ) (l r n : ℕ) (L₀ : Fin m → Input → ℂ) : Grid m :=
  fun i k => let a := unit r n
             atBox β l (face 2 r 0 (L₀ k) (L₀ i)) a a (2*a)

def middle (β : ℝ) (l r n : ℕ) (L₀ : Fin m → Input → ℂ) : Table m :=
  fun i k => let a := unit r n
             atBox β l (face 2 (r+1+r) (2*n) (crossed r L₀ i) (crossed r L₀ k)) a a (6*a)

theorem priced (v : 0 ≤ β) (l : ℕ) (y : Charted 2 r L₀)
    (u : L₀ i₀ = fun _ => 1) (p₀ : 0 < n) :
    Fits i₀ (Quantize.rate (priceAt β l (unit r n) (4*unit r n)) (front β l r n L₀))
      (Quantize.rate (priceAt β l (unit r n) (2*unit r n)) (rear β l r n L₀))
      (Quantize.rate (priceAt β l (unit r n) (6*unit r n)) (middle β l r n L₀)) := by
  let a := unit r n
  have d := Quantize.Fits.scale (actual v l y u p₀) (bareList l β a a 0 ^ a)⁻¹
  unfold Quantize.rate at d
  simp only [triplet,a,ground v] at d
  exact d

#print axioms actual
#print axioms ground
#print axioms priced

end YMCS.Marked.Corner.FrozenRank
