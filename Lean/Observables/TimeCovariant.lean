import TimeRepresentatives

/-!
# The full time differential in any representatives on the torus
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

def fullTime (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y T : ℝ) (P : Plan m) (v : ℝ × Times m) :=
  curve π₀ l X Y (vary P v.2) (T+v.1)

lemma in_chart (h : Admissible X Y T (wind P b₀ T)) (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) :
    fullTime π₀ l X Y T P =ᶠ[𝓝 0] (fullTime π₀ l X Y T (wind P b₀ T)) ∘ shear b₀ := by
  have v : Tendsto (fun z => (shear b₀ z).2) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_snd.comp (shear b₀).continuous).tendsto 0
  have t : Tendsto (fun z : ℝ × Times m => T+z.1) (𝓝 0) (𝓝 T) := by
    simpa using (continuous_fst.tendsto (0:ℝ × Times m)).const_add T
  have r := h.near (ξ:=fun z => (vary (wind P b₀ T) (shear b₀ z).2).pos)
    tendsto_const_nhds tendsto_const_nhds t (vary_limit _ v)
  filter_upwards [r] with z a
  have q : Clear (wind (vary P z.2) b₀ (T+z.1)) (cell (T+z.1) X Y) := by
    rw [moved]
    exact a.1
  have w := wind_value q l π₀
  rw [moved] at w
  exact w

theorem covariant (h : Admissible X Y T (wind P b₀ T)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasFDerivAt (fullTime π₀ l X Y T P)
      ((differential π₀ l X Y T (wind P b₀ T)).comp (shear b₀)) 0 := by
  have y := h.total (fun j => (a j).wind b₀ (show 0 < T from h.1.1 2)) l p
  have u : HasFDerivAt (fullTime π₀ l X Y T (wind P b₀ T))
      (differential π₀ l X Y T (wind P b₀ T)) (shear b₀ 0) := by
    rw [map_zero]
    exact y
  exact (u.comp 0 (shear b₀).hasFDerivAt).congr_of_eventuallyEq (in_chart h π₀ l)

theorem physical_time (c : Clear P (cell T X Y)) (a : ∀ j, Isolated P T j) (l : ℕ) :
    DifferentiableAt ℝ (fullTime Complex.reCLM l X Y T P) 0 ∧
    DifferentiableAt ℝ (fullTime Complex.imCLM l X Y T P) 0 := by
  obtain ⟨_,h⟩ := representatives c
  exact ⟨(covariant h a l Complex.abs_re_le_norm).differentiableAt,
    (covariant h a l Complex.abs_im_le_norm).differentiableAt⟩

#print axioms in_chart
#print axioms covariant
#print axioms physical_time

end YMCS.Marked.InfiniteBox.Cylinder.Motion
