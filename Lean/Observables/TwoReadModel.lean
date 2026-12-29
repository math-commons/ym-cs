import TwoReadTail

/-!
# The signed marked trace is uniformly approximated by an affine function of the second weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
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
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}

lemma center_affine (a b p g : ℂ) (m t : ℝ) :
    (m:ℂ)*(g-p) - ((a-p)+(t:ℂ)*(b-p)) =
      ((m:ℂ)*g-(a+(t:ℂ)*b)) - ((m-(1+t):ℝ):ℂ)*p := by
  push_cast
  ring

theorem Expansion.affine {h : HeatList f W} {p : 0 < R}
    (a : Expansion h p g K) (j : R < U) (b : 0 < unitWeight W 1)
    (u : leftOver f W 2 U ≤ δ) (v : |K| ≤ H) (c : ℂ) :
    ControlledLine f W g c U (√(H*δ) + δ*‖c‖) := by
  obtain ⟨y,k,e⟩ := a.series
  let B := ((unitWeight W 1 ^ (-(R/2)) : ℝ):ℂ)*conj (y 1)
  refine ⟨conj (y 0)-c,B-c,?_⟩
  intro t q
  have i := p.trans j
  have w := leftOver_decreases h 2 i (show U ≤ 2*t-R by linarith)
  have z := (e t (j.trans_le q)).2 2
  rw [first_two h b] at z
  rw [center_affine,← leftOver_two h]
  refine (norm_sub_le _ _).trans (add_le_add (le_sqrt_of_sq_le ?_) ?_)
  · exact z.trans (mul_le_mul (k.trans v) (w.trans u)
      (leftOver_pos h 2 (by linarith)) ((abs_nonneg _).trans v))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (leftOver_pos h 2 (i.trans_le q))]
  exact mul_le_mul_of_nonneg_right ((leftOver_decreases h 2 i q).trans u) (norm_nonneg _)

#print axioms center_affine
#print axioms Expansion.affine

end YMCS.Marked.InfiniteBox.Cylinder
