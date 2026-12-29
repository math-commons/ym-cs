import ChoiceCluster

/-!
# Only the stationary projection matters to a long-time limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

variable [CompleteSpace E]
open FourStrip (centered_front centered projected inner_linear)
open Quantized (rows)

lemma mean_inner (t : InfiniteBox.Theory l F ψ) (x : StateWord) :
    mean l x = ⟪ψ empty,vacuumPart F (ψ x)⟫_ℂ := by
  have a := Space.vac_rest F (ψ x) _ t.vacuum.2
  rw [_root_.inner_sub_right,t.products.inner,Cylinder.plane_mean] at a
  exact sub_eq_zero.mp a

lemma mean_sum (t : InfiniteBox.Theory l F ψ) (R : Fin m → StateWord) (c : Fin m → ℂ) :
    sumAt c R (mean l) = ⟪ψ empty,FourStrip.linear c (rows F ψ R)⟫_ℂ := by
  simp only [sumAt,FourStrip.linear,Quantized.rows,inner_sum,inner_smul_right,mean_inner t]

theorem Converges.project [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (c : Fin m → ℂ) (R : Fin m → StateWord) :
    ‖sumAt c R χ - sumAt c R (mean l)‖^2 ≤ ‖FourStrip.linear c (rows F ψ R)‖^2 * (r-1:ℝ) := by
  have a := (Complex.continuous_re.tendsto _).comp
    (FourStrip.contract_limit c c (centered_front s t R))
  have w : (FourStrip.contract c c (projected F ψ R)).re = ‖FourStrip.linear c (rows F ψ R)‖^2 := by
    rw [← Crossing.self_real,inner_linear];rfl
  rw [w] at a
  have k := a.abs.mul_const (r-1:ℝ)
  rw [abs_of_nonneg (sq_nonneg _)] at k
  apply ge_of_tendsto k
  refine .of_forall fun n => ?_
  have y := g.bound h s c (FourStrip.centered R n)
  have i : sumAt c (FourStrip.centered R n) χ = sumAt c R χ := by
    simp only [sumAt,FourStrip.centered,g.wait h]
  have j : sumAt c (FourStrip.centered R n) (mean l) = sumAt c R (mean l) := by
    simp only [mean_sum t,FourStrip.linear,Quantized.rows,FourStrip.centered,← t.shifts.2,Inertia.proj_time]
  rw [i,j] at y
  exact y

theorem Converges.null [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (b : FourStrip.linear c₀ (rows F ψ R) = 0) :
    sumAt c₀ R χ = 0 := by
  have a := g.project h s t c₀ R
  rw [mean_sum t,b,inner_zero_right,sub_zero,norm_zero,zero_pow (by decide),zero_mul] at a
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (sumAt c₀ R χ)])

#print axioms mean_inner
#print axioms mean_sum
#print axioms Converges.project
#print axioms Converges.null

end YMCS.Marked.InfiniteBox.Choice
