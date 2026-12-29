import TimePeriodStep

/-!
# Differentiating the circumference and all insertion times together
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

def differential (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y T : ℝ) (P : Plan m) :
    ℝ × Times m →L[ℝ] ℝ :=
  deriv (curve π₀ l X Y P) T • ContinuousLinearMap.fst ℝ ℝ (Times m) +
    (gradient π₀ l X Y T P).comp (ContinuousLinearMap.snd ℝ ℝ (Times m))

def finiteDiff (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m) (E : Coordinates m)
    (D₁ : Mesh 1 → ℕ) (w : Mesh 1) : ℝ × Times m →L[ℝ] ℝ :=
  ((π₀ (Interior.readAt l A B P E w (D₁ w+1)) - π₀ (Interior.readAt l A B P E w (D₁ w)))/w.a) •
    ContinuousLinearMap.fst ℝ ℝ (Times m) +
    (discreteGradient π₀ l A B P E D₁ w).comp (ContinuousLinearMap.snd ℝ ℝ (Times m))

lemma vary_zero (P : Plan m) : vary P 0 = P := by simp [vary]

theorem Admissible.total (h : Admissible X Y T P) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasFDerivAt (fun v : ℝ × Times m => curve π₀ l X Y (vary P v.2) (T+v.1))
      (differential π₀ l X Y T P) 0 := by
  have y : Tendsto Prod.snd (𝓝 (0 : ℝ × Times m)) (𝓝 0) := continuous_snd.tendsto _
  have x : Tendsto Prod.fst (𝓝 (0 : ℝ × Times m)) (𝓝 0) := continuous_fst.tendsto _
  have u := (h.linear l p y x).trans_isBigO (isBigO_of_le _ norm_fst_le)
  have w := hasFDerivAt_iff_isLittleO_nhds_zero.mp (strict h.1 a l p).hasFDerivAt
  have v := (w.comp_tendsto y).trans_isBigO (isBigO_of_le _ norm_snd_le)
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine (u.add v).congr (fun b => ?_) (fun _ => rfl)
  simp [Function.comp,differential,vary_zero]
  ring

theorem Admissible.discrete_total (h : Admissible A.size B.size T P)
    (a : ∀ j, Isolated P T j) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (finiteDiff π₀ l A B P E D₁) BoxControl.fine
      (𝓝 (differential π₀ l A.size B.size T P)) := by
  have v : Continuous (fun D : Times m →L[ℝ] ℝ =>
      D.comp (ContinuousLinearMap.snd ℝ ℝ (Times m))) := by fun_prop
  exact ((h.one l p e t).smul tendsto_const_nhds).add
    ((v.tendsto _).comp (discrete h.1 a l p e t))

#print axioms vary_zero
#print axioms Admissible.total
#print axioms Admissible.discrete_total

end YMCS.Marked.InfiniteBox.Cylinder.Motion
