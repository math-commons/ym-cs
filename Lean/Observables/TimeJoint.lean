import TimeGradient

/-!
# The gradient as a continuous observable and a limit of signed readings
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

def discreteGradient (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m) (E : Coordinates m)
    (D₁ : Mesh 1 → ℕ) (w : Mesh 1) : Times m →L[ℝ] ℝ :=
  ∑ j, increment π₀ l A B P E (alone j) D₁ w •
    (ContinuousLinearMap.proj j : Times m →L[ℝ] ℝ)

theorem discrete (c : Clear P (cell T A.size B.size)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (discreteGradient π₀ l A B P E D₁) BoxControl.fine
      (𝓝 (gradient π₀ l A.size B.size T P)) := by
  unfold discreteGradient gradient
  exact tendsto_finsetSum univ fun j _ => ((insertion (a j) c l p e t).2.smul
    tendsto_const_nhds)

theorem continuous_gradient [φ.IsCountablyGenerated] (c : Clear ⟨p₀,τ⟩ (cell T X Y))
    (a : ∀ j, Isolated ⟨p₀,τ⟩ T j) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) :
    Tendsto (fun i => gradient π₀ l (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩) φ
      (𝓝 (gradient π₀ l X Y T ⟨p₀,τ⟩)) := by
  unfold gradient
  refine tendsto_finsetSum univ fun j _ => ?_
  obtain ⟨_,h⟩ := (a j).packet.cuts c
  exact (h.smooth l p x y t e).2.smul tendsto_const_nhds

def Joint (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (T : ℝ) (P : Plan m)
    (E : Coordinates m) (D₁ : Mesh 1 → ℕ) :=
  HasStrictFDerivAt (fun v => curve π₀ l A.size B.size (vary P v) T)
    (gradient π₀ l A.size B.size T P) 0 ∧
  Tendsto (discreteGradient π₀ l A B P E D₁) BoxControl.fine
    (𝓝 (gradient π₀ l A.size B.size T P))

theorem joint (c : Clear P (cell T A.size B.size)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (e : Tracks P E) (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Joint Complex.reCLM l A B T P E D₁ ∧ Joint Complex.imCLM l A B T P E D₁ :=
  ⟨⟨strict c a l Complex.abs_re_le_norm,discrete c a l Complex.abs_re_le_norm e t⟩,
   ⟨strict c a l Complex.abs_im_le_norm,discrete c a l Complex.abs_im_le_norm e t⟩⟩

#print axioms discrete
#print axioms continuous_gradient
#print axioms joint

end YMCS.Marked.InfiniteBox.Cylinder.Motion
