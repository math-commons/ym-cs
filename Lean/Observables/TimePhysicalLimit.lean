import TimeCovariant

/-!
# A common signed estimator of the full differential in any chart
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

def evaluated (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m)
    (E : Coordinates m) (D₁ : Mesh 1 → ℕ) (T : ℝ) (b₀ : Fin m → ℤ) (w : Mesh 1) :=
  (finiteDiff π₀ l A B (wind P b₀ T) (reroute E b₀ D₁) D₁ w).comp (shear b₀)

def Recovers (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m)
    (E : Coordinates m) (D₁ : Mesh 1 → ℕ) (T : ℝ) (b₀ : Fin m → ℤ) :=
  Tendsto (evaluated π₀ l A B P E D₁ T b₀) BoxControl.fine
    (𝓝 (fderiv ℝ (fullTime π₀ l A.size B.size T P) 0))

theorem estimator (h : Admissible A.size B.size T (wind P b₀ T))
    (a : ∀ j, Isolated P T j) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Recovers π₀ l A B P E D₁ T b₀ := by
  have r := h.discrete_total (fun j => (a j).wind b₀ (show 0 < T from h.1.1 2))
    l p (reroute_tracks e b₀ t) t
  have v : Continuous (fun D : ℝ × Times m →L[ℝ] ℝ => D.comp (shear b₀)) := by fun_prop
  unfold Recovers
  rw [(covariant h a l p).fderiv]
  exact (v.tendsto _).comp r

theorem physical_limit (c : Clear P (cell T A.size B.size)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (e : Tracks P E) (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    ∃ b₀, Admissible A.size B.size T (wind P b₀ T) ∧
      Recovers Complex.reCLM l A B P E D₁ T b₀ ∧ Recovers Complex.imCLM l A B P E D₁ T b₀ := by
  obtain ⟨b,h⟩ := representatives c
  exact ⟨b,h,estimator h a l Complex.abs_re_le_norm e t,
    estimator h a l Complex.abs_im_le_norm e t⟩

#print axioms estimator
#print axioms physical_limit

end YMCS.Marked.InfiniteBox.Cylinder.Motion
