import ChoiceDensity

/-!
# Reflection positivity forces nonnegative sector coefficients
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

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

omit [CompleteSpace E] in
lemma read_row (B : E →L[ℂ] E) (A : Fin m → E) (c : Fin m → ℂ) :
    ⟪FourStrip.linear c A,B (FourStrip.linear c A)⟫_ℂ =
      FourStrip.contract c c (fun i j => ⟪A j,B (A i)⟫_ℂ) := by
  have w : B (FourStrip.linear c A) = FourStrip.linear c (fun i => B (A i)) := by
    simp only [FourStrip.linear,map_sum,map_smul]
  rw [w,inner_linear]

lemma row_tends (p : Scalar l r) (t : InfiniteBox.Theory l F ψ)
    (R : Fin m → StateWord) (c : Fin m → ℂ) :
    Tendsto (fun k => FourStrip.linear c (fun i => ψ (FourStrip.centered R k i))) atTop
      (𝓝 (FourStrip.linear c (rows F ψ R))) := by
  simp only [FourStrip.linear,Quantized.rows,FourStrip.centered,← t.shifts.2]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (Crossing.horizontal p t _)

theorem Converges.nonnegative [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (e : Represents F ψ R₀)
    (S : Sectors F ψ R₀ n) (w : RepresentsLaw F ψ D₀ χ) (i : Fin n) :
    0 ≤ D₀ (S.vec i) := by
  obtain ⟨m,_,R,c,b⟩ := Multiples.rows s t _ (S.joint i).1
  have a := row_tends s t R c
  change FourStrip.linear c (rows F ψ R) = S.vec i at b
  rw [b] at a
  have k := a.inner ((density S D₀).continuous.continuousAt.tendsto.comp a) (𝕜:=ℂ)
  rw [density_own s t e] at k
  apply ge_of_tendsto k
  refine .of_forall fun k => ?_
  have y := g.positive (c₀:=c) h (FourStrip.centered R k)
  simp only [w.density s t e S] at y
  rw [Function.comp_apply,read_row]
  exact y

#print axioms read_row
#print axioms row_tends
#print axioms Converges.nonnegative

end YMCS.Marked.InfiniteBox.Choice
