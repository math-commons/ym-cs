import LongBoxes

/-!
# Precisely when the torus heat-list gap is uniform in the area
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

def Unsplit (sp : Spectrum (Stress.rect Z₀)) (d : ℕ) :=
  ∀ M, ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y → Flat (sp.L X Y) d

def UniformSeparation (sp : Spectrum (Stress.rect Z₀)) (σ : ℝ) :=
  ∀ M, ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y → Stress.Beyond (sp.L X Y) σ

theorem Unsplit.separation (g : Unsplit sp d) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (v : 0 < μ) (b : 0 < C) : UniformSeparation sp (μ/2) := by
  intro M
  filter_upwards [g M,grow_two.eventually (bands a p v b sp M)] with n h w
  intro X Y r
  exact (w X r.1 Y r.2).beyond (h X Y r)

theorem UniformSeparation.flat (g : UniformSeparation sp σ) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (v : 0 < μ) (b : 0 < C) (s : 0 < σ) : Unsplit sp d := by
  have f := (exp_fades (half_pos v) (2*√(108*C))).eventually (gt_mem_nhds s)
  intro M
  filter_upwards [g M,grow_two.eventually (bands a p v b sp M),grow_two.eventually f,
    grow_two.eventually (eventually_ge_atTop 1)] with n h w y u
  intro X Y r
  exact (w X r.1 Y r.2).flat_of_beyond (h X Y r)
    (lt_of_lt_of_le y (le_mul_of_one_le_right s.le u))

theorem choice (sp : Spectrum (Stress.rect Z₀)) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (v : 0 < μ) (b : 0 < C) :
    Unsplit sp d ↔ ∃ σ, 0 < σ ∧ UniformSeparation sp σ := by
  refine ⟨fun h => ⟨_,half_pos v,h.separation a p v b⟩,?_⟩
  rintro ⟨_,s,h⟩
  exact h.flat a p v b s

def UniformCylinders (l : ℕ) (σ : ℝ) :=
  ∀ M, ∀ᶠ n in atTop, ∀ S : Base, crossSection n M S.x S.y →
    Constructed S l ∧ Gapped S l σ

theorem UniformSeparation.cylinders (g : UniformSeparation sp σ) (f : Replicas.Profile l Z₀)
    (s : 0 < σ) : UniformCylinders l σ := by
  intro M
  filter_upwards [g M] with n a
  intro S h
  exact ⟨construct S l,(from_spectrum (S:=S) f (sp.heat _ _ S.px S.py) s (a _ _ h)).2.2⟩

#print axioms Unsplit.separation
#print axioms UniformSeparation.flat
#print axioms choice
#print axioms UniformSeparation.cylinders

end YMCS.Marked.InfiniteBox.Cylinder
