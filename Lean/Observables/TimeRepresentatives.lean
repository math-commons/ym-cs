import TimeDifferential

/-!
# Simultaneous changes in a moving choice of time representatives
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

variable {b₀ : Fin m → ℤ} {o : Fin m}

open Asymptotics

lemma representatives (c : Clear P (cell T X Y)) :
    ∃ b₀, Admissible X Y T (wind P b₀ T) := by
  let S := fun j => decide (∃ n : ℤ, (P.pos j 2 - 0)/T = (n:ℝ))
  have h : Packet P S T 0 := by intro j; simp [S]
  obtain ⟨b,w⟩ := h.cuts c
  exact ⟨b,w.1⟩

lemma Isolated.wind (a : Isolated P T o) (b : Fin m → ℤ) (p : 0 < T) :
    Isolated (Motion.wind P b T) T o := by
  intro j h n y
  apply a j h (n-b j+b o)
  simp only [Motion.wind,if_true] at y
  rw [div_eq_iff p.ne'] at y ⊢
  push_cast
  linarith

def shear (b : Fin m → ℤ) : ℝ × Times m →L[ℝ] ℝ × Times m :=
  let x := ContinuousLinearMap.fst ℝ ℝ (Times m)
  let y := ContinuousLinearMap.snd ℝ ℝ (Times m)
  x.prod (y + x.smulRight (fun j => (b j:ℝ)))

lemma moved (P : Plan m) (b : Fin m → ℤ) (T : ℝ) (v : ℝ × Times m) :
    wind (vary P v.2) b (T+v.1) = vary (wind P b T) (shear b v).2 := by
  simp only [wind,vary]
  congr 1
  funext j i
  by_cases h : i = 2
  · simp [h,shear]
    ring
  simp [h]

#print axioms representatives
#print axioms Isolated.wind
#print axioms moved

end YMCS.Marked.InfiniteBox.Cylinder.Motion
