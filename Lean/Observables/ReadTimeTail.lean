import ReadTimeBound

/-!
# Any prescribed thermal rank gives a uniformly vanishing truncation error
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

def Population (f : ℝ → ℝ) (W : ℕ → ℝ) (d : ℕ) (U δ : ℝ) :=
  heatMass f W U ≤ (d:ℝ)+1 ∧ leftOver f W d U ≤ δ

lemma BandAt.population (y : BandAt W f d U z C μ) (a : 7*(C*exp (-μ*U)) ≤ 1)
    (b : 7*(C*exp (-μ*U)) + (d:ℝ)*(2*√(108*C)*exp (-(μ/2)*U)) ≤ δ) :
    Population f W d U δ := by
  refine ⟨y.mass.trans (add_le_add le_rfl a),?_⟩
  let E := 2*√(108*C)*exp (-(μ/2)*U)
  have t : (d:ℝ)*(1-E) ≤ ∑ i ∈ range d, unitWeight W i ^ U := by
    rw [← card_range d,← nsmul_eq_mul,← sum_const]
    rw [card_range]
    refine sum_le_sum fun i j => ?_
    obtain ⟨p,w⟩ := spread y.split y.rank y.coeff (mem_range.mp j)
    rw [Stress.unit_exp y.list p]
    unfold E
    linarith only [w,add_one_le_exp (-Stress.jump W i*U)]
  unfold leftOver
  unfold E at t
  linarith only [y.mass,b,t]

lemma Grows.population (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀))
    (a : Fast (Stress.rect Z₀) z d C μ) (p : 0 < d) (v : 0 < μ) (b : 0 < C) (e : 0 < δ) :
    ∀ᶠ i in J, Population (baseTrace Z₀ (B₀ i)) (sp.L (B₀ i).x (B₀ i).y)
      d (anchorTime N₀ i) δ := by
  have y := grow_two.comp g.1
  have q := ((exp_fades v C).comp y).const_mul 7
  rw [mul_zero] at q
  have r := ((exp_fades (half_pos v) (2*√(108*C))).comp y).const_mul (d:ℝ)
  have u := q.add r
  rw [mul_zero,add_zero] at u
  filter_upwards [g.bands_at sp a p v b,q.eventually (gt_mem_nhds one_pos),
    u.eventually (gt_mem_nhds e)] with i m x t
  exact m.population x.le t.le

#print axioms BandAt.population
#print axioms Grows.population

end YMCS.Marked.InfiniteBox.Cylinder
