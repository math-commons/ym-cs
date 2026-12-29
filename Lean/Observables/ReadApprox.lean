import ReadTimeSet

/-!
# Approximate a centered correlation by a finite exponential sum with uniform error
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

variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}
variable {S : Base}

def Approximated (f : ℝ → ℝ) (W : ℕ → ℝ) (d : ℕ) (g : ℝ → ℂ) (c : ℂ) (U ε : ℝ) :=
  ∃ b : ℕ → ℂ, ∀ t, U ≤ t →
    ‖(heatMass f W t : ℂ)*(g t-c) - evalAt (range d) (powerAt W) b t‖ ≤ ε

lemma center_sum (a b c : ℂ) (m t : ℝ) :
    (m:ℂ)*(a-c) - (b-(t:ℂ)*c) = ((m:ℂ)*a-b) - ((m-t:ℝ):ℂ)*c := by
  push_cast
  ring

theorem Expansion.approximate {h : HeatList f W} {p : 0 < R}
    (a : Expansion h p g K) (j : R < U)
    (u : leftOver f W d U ≤ δ) (v : |K| ≤ H) (c : ℂ) :
    Approximated f W d g c U (√(H*δ) + δ*‖c‖) := by
  obtain ⟨y,k,e⟩ := a.series
  refine ⟨amplitudes W y R c,fun t q => ?_⟩
  have i := p.trans j
  have w := leftOver_decreases h d i (show U ≤ 2*t-R by linarith)
  have z := (e t (j.trans_le q)).2 d
  rw [eval_amplitudes h p (j.trans_le q),center_sum]
  refine (norm_sub_le _ _).trans (add_le_add (le_sqrt_of_sq_le ?_) ?_)
  · exact z.trans (mul_le_mul (k.trans v) (w.trans u)
      (leftOver_pos h d (by linarith)) ((abs_nonneg _).trans v))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr
    (sub_nonneg.mp (leftOver_pos h d (i.trans_le q))))]
  exact mul_le_mul_of_nonneg_right ((leftOver_decreases h d i q).trans u) (norm_nonneg _)

#print axioms center_sum
#print axioms Expansion.approximate

end YMCS.Marked.InfiniteBox.Cylinder
