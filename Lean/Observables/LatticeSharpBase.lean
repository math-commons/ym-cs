import LatticeSharpHeat
import MarkedCylinder
import CylRankVacuum

/-!
# A simple leading state and full thermal subrates on all large continuum bases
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}

open Discrete (bind_limit from_bind eventually_clear moving_all)
variable {Y₀ : ι → Locations m} {ξ : Locations m} {S : Base}
open ThermalBound (Scalar)
open Discrete (width_tracks scale_tracks scale_eq width_large)
open Five.Exterior.Slab.AlongTime.Lattice (width StrictStart strict_late GridRate)
variable {L₁ R : ℝ} {D₁ : Beam}

lemma one_from_heat (h : HeatList f W) (v : 0 < ρ) (q : 0 < T)
    (a : Stress.heatMass f W T ≤ 1 + exp (-ρ*T)) :
    Stress.Edge W 1 ∧ Stress.Beyond W ρ := by
  obtain ⟨d,m⟩ := Stress.edge_exists h
  have l := (m.mass_lower h q).trans a
  have u : exp (-ρ*T) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr v) q)
  have e : d < 2 := by exact_mod_cast (by linarith : (d:ℝ) < 2)
  have k : d = 1 := by have := m.1;omega
  subst d
  refine ⟨m,fun j g => ?_⟩
  have b := Real.rpow_le_rpow (Stress.unit_bounds h j).1
    (div_le_div_of_nonneg_right (h.2.1 (m.minimal g)) h.top.le) q.le
  rw [Stress.unit_exp h g.1 T] at b
  have y := (m.floor h q).trans a
  rw [Nat.cast_one] at y
  have o := exp_le_exp.mp (b.trans (le_of_add_le_add_left y))
  exact le_of_mul_le_mul_right (by linarith only [o] : ρ*T ≤ Stress.jump W j*T) q

theorem sharp_base (h : StrictStart Z₀ L₁ (ρ*L₁)) (f : Replicas.Profile l Z₀)
    (sp : Spectrum (Stress.rect Z₀)) (v : 0 < ρ) (S : Base) (p : L₁ < S.x) (q : L₁ < S.y) :
    Stress.Edge (sp.L S.x S.y) 1 ∧ Stress.Beyond (sp.L S.x S.y) ρ := by
  let A : Beam := LengthChange.regular (D:=id) BoxControl.shrinks S.px
  let B : Beam := LengthChange.regular (D:=id) BoxControl.shrinks S.py
  have d := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const h.1
  obtain ⟨i,u,t⟩ := ((d.eventually (eventually_gt_atTop S.x)).and
    (d.eventually (eventually_gt_atTop S.y))).exists
  exact one_from_heat (sp.heat S.x S.y S.px S.py) v (S.px.trans u)
    (sharp_heat (i:=i) h f sp A B p q u t)

def AllBases (l : ℕ) (R σ : ℝ) :=
  ∀ S : Base, R ≤ S.x → R ≤ S.y →
    Constructed S l ∧ Returns l S.x S.y σ ∧ Decay S l σ ∧ Gapped S l σ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {F : CommonTime.Flow E} {φ : Word S → E}, Theory l F φ → UniqueVacuum F φ

theorem strict_bases (h : StrictStart Z₀ L₁ (ρ*L₁)) (f : Replicas.Profile l Z₀)
    (sp : Spectrum (Stress.rect Z₀)) (v : 0 < σ) (g : σ ≤ ρ) : AllBases l (2*L₁) σ := by
  intro S x y
  obtain ⟨m,b⟩ := sharp_base h f sp (v.trans_le g) S (by linarith [h.1]) (by linarith [h.1])
  have d : Stress.Beyond (sp.L S.x S.y) σ := fun j e => g.trans (b j e)
  have w := sp.heat S.x S.y S.px S.py
  have t := (from_spectrum (S:=S) f w v d).2
  exact ⟨construct S l,full_returns f w S.px S.py d,t.1,t.2,fun a => a.unique f w m⟩

#print axioms one_from_heat
#print axioms sharp_base
#print axioms strict_bases

end YMCS.Marked.InfiniteBox.Cylinder
