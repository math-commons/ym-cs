import ChoiceFixed

/-!
# The change of period estimate at every late comparable spatial base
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

def allowance (d : ℕ) (μ : ℝ) (n : ℕ) :=
  (d:ℝ) + 7*(pref d*Real.exp (-μ*(2*n))) - 1

lemma all_times (f : Replicas.Profile l Z₀) (w : ∀ i, Cylinder.Fits (R i).data (3*n))
    (q : 0 < n) (x : 0 < X) (y : 0 < Y) (p : 2*(n:ℝ) ≤ T)
    (g : room R X Y (2*n)) (k : room R X Y T) (c : Fin m → ℂ)
    (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (b : Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W (2*n) ≤ H) :
    ‖sumAt c R (reading l X Y T) - sumAt c R (reading l X Y (2*n))‖^2 ≤
      |testAt c R (readPair l (cell (2*n) X Y))| * (H-1) := by
  have v : 0 < 2*(n:ℝ) := by positivity
  have u : 0 < T+(T-2*n) := add_pos_of_pos_of_nonneg (v.trans_le p) (sub_nonneg.mpr p)
  exact (two f w q x y p g k c).trans (mul_le_mul (le_abs_self _)
    ((price_mass h x y v p).trans (sub_le_sub b le_rfl)) (price_nn h v u) (abs_nonneg _))

def sample (l : ℕ) (S : Cylinder.Base) (T : ℝ) := reading l S.x S.y T

lemma late_room (g : Grows J B₀ N₀) (R : Fin m → StateWord) :
    ∀ᶠ i in J, ∀ T, anchorTime N₀ i ≤ T → room R (B₀ i).x (B₀ i).y T := by
  filter_upwards [eventually_all.mpr fun j => g.clear (R j).upper.1,
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      g.clear (pair_inj (R j).upper (R k).upper)] with i a b
  exact fun T h => ⟨fun j => a j T h,fun j k => b j k T h⟩

theorem compare (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (g : Grows J B₀ N₀) (R : Fin m → StateWord) (c : Fin m → ℂ) :
    ∀ᶠ i in J, ∀ T, anchorTime N₀ i ≤ T →
    ‖sumAt c R (sample l (B₀ i) T) - sumAt c R (sample l (B₀ i) (anchorTime N₀ i))‖^2 ≤
      |testAt c R (readPair l ((B₀ i).period (N₀ i)))| * allowance d μ (N₀ i) := by
  obtain ⟨sp⟩ := spectra (regular f).trace
  have t := late_room g R
  obtain ⟨y,M,w⟩ := g
  filter_upwards [t,w,y.eventually (eventually_gt_atTop 0),
    y.eventually (eventually_all.mpr fun j => upper_fits (R j).upper),
    (grow_two.comp y).eventually (bands a p v (LimitRank.pref_pos d) sp M)] with i r q z b u
  intro T h
  obtain ⟨x,y⟩ := q.pos z
  exact all_times f b z x y h (r _ le_rfl) (r _ h) c (sp.heat _ _ x y) (u _ q.1 _ q.2).mass

#print axioms all_times
#print axioms late_room
#print axioms compare

end YMCS.Marked.InfiniteBox.Choice
