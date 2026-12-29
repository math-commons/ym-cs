import TwoReadBoxes

/-!
# Smallness of the discarded thermal population on growing bases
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

def TwoWeights (f : ℝ → ℝ) (W : ℕ → ℝ) (U δ : ℝ) :=
  0 < unitWeight W 1 ∧ 3/4 ≤ unitWeight W 1 ^ U ∧
    heatMass f W U ≤ 3 ∧ leftOver f W 2 U ≤ δ

lemma BandAt.two_weights (y : BandAt W f 2 U z C μ)
    (a : 7*(C*exp (-μ*U)) ≤ 1)
    (b : 2*√(108*C)*exp (-(μ/2)*U) ≤ 1/4)
    (c : 7*(C*exp (-μ*U)) + 2*√(108*C)*exp (-(μ/2)*U) ≤ δ) :
    TwoWeights f W U δ := by
  obtain ⟨p,t⟩ := spread y.split y.rank y.coeff (show 1 < 2 by decide)
  have w : 1-2*√(108*C)*exp (-(μ/2)*U) ≤ unitWeight W 1 ^ U := by
    rw [Stress.unit_exp y.list p]
    linarith only [t,add_one_le_exp (-Stress.jump W 1*U)]
  have q := y.mass
  push_cast at q
  refine ⟨div_pos p y.list.top,by linarith only [b,w],by linarith only [a,q],?_⟩
  rw [leftOver_two y.list]
  linarith only [w,c,q]

lemma Grows.two_weights (g : Grows J B₀ N₀) (sp : Spectrum (Stress.rect Z₀))
    (a : Fast (Stress.rect Z₀) z 2 C μ) (v : 0 < μ) (b : 0 < C) (e : 0 < δ) :
    ∀ᶠ i in J, TwoWeights (baseTrace Z₀ (B₀ i)) (sp.L (B₀ i).x (B₀ i).y)
      (anchorTime N₀ i) δ := by
  have y := grow_two.comp g.1
  have q := ((exp_fades v C).comp y).const_mul 7
  rw [mul_zero] at q
  have r := (exp_fades (half_pos v) (2*√(108*C))).comp y
  have u := q.add r
  rw [add_zero] at u
  filter_upwards [g.bands_at sp a (by decide) v b,q.eventually (gt_mem_nhds one_pos),
    r.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    u.eventually (gt_mem_nhds e)] with i m x w t
  exact m.two_weights x.le w.le t.le

#print axioms BandAt.two_weights
#print axioms Grows.two_weights

end YMCS.Marked.InfiniteBox.Cylinder
