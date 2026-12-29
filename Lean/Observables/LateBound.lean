import LateMass
import LateEmpty

/-!
# Uniform bounds for every later time from a single connected variance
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

theorem at_all_times (f : Replicas.Profile l Z₀) (g : Fits P (3*n)) (q : 0 < n)
    (x : 0 < X) (y : 0 < Y) (p : 2*(n:ℝ) ≤ T)
    (i : Clear (pair P P) (cell (2*n) X Y))
    (j : Clear P (cell (2*n) X Y)) (k : Clear P (cell T X Y))
    (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (b : Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W (2*n) ≤ H) :
    dist (torus l X Y P T) (torus l X Y P (2*n))^2 ≤
      |connected l X Y P (2*n)| * (H-1) := by
  have w : 0 < 2*(n:ℝ) := by positivity
  have u : 0 < T+(T-2*n) := add_pos_of_pos_of_nonneg (w.trans_le p) (sub_nonneg.mpr p)
  exact (short_centered f g q x y p i j k).trans (mul_le_mul (le_abs_self _)
    ((price_mass h x y w p).trans (sub_le_sub b le_rfl)) (price_nn h w u) (abs_nonneg _))

theorem variance_bound (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (b : 0 < C) (v : 0 < μ) (w : Upper P) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y →
      ∀ T, 2*(n:ℝ) ≤ T →
      dist (torus l X Y P T) (torus l X Y P (2*n))^2 ≤
        |connected l X Y P (2*n)| * (d+7*(C*exp (-μ*(2*n)))-1) := by
  obtain ⟨sp⟩ := spectra (regular f).trace
  filter_upwards [upper_fits w,clear_late w.1 M,clear_late (pair_inj w w) M,
      eventually_gt_atTop 0,grow_two.eventually (bands a p v b sp M)] with n g k j i u
  intro X Y r t h
  obtain ⟨x,y⟩ := r.pos i
  exact at_all_times f g i x y h (j _ _ r _ le_rfl) (k _ _ r _ le_rfl) (k _ _ r _ h)
    (sp.heat X Y x y) (u X r.1 Y r.2).mass

#print axioms at_all_times
#print axioms variance_bound

end YMCS.Marked.InfiniteBox.Cylinder
