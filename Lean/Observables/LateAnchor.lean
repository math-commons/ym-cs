import LateEmpty

/-!
# Connected limits on comparable reference boxes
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

def anchorTime (N : ι → ℕ) (i : ι) := 2*(N i:ℝ)

lemma Grows.comparable (g : Grows J B₀ N₀) :
    Comparable J (fun i => (B₀ i).period (N₀ i)) := by
  obtain ⟨y,M,w⟩ := g
  refine ⟨anchorTime N₀,max M 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    grow_two.comp y,?_⟩
  filter_upwards [w] with i b
  have h := mul_le_mul_of_nonneg_right (le_max_left M 1) (show 0 ≤ 2*(N₀ i:ℝ) by positivity)
  have u := le_mul_of_one_le_left (show 0 ≤ 2*(N₀ i:ℝ) by positivity) (le_max_right M 1)
  intro j
  fin_cases j
  · exact ⟨b.1.1,b.1.2.trans h⟩
  · exact ⟨b.2.1,b.2.2.trans h⟩
  exact ⟨le_rfl,u⟩

lemma Grows.anchor (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r) (w : Function.Injective P.pos) :
    Tendsto (fun i => torus l (B₀ i).x (B₀ i).y P (anchorTime N₀ i)) J (𝓝 (plane l P)) :=
  InfiniteBox.limit s w g.comparable

lemma Grows.variance (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r) (w : Upper P) :
    Tendsto (fun i => connected l (B₀ i).x (B₀ i).y P (anchorTime N₀ i)) J
      (𝓝 (fluctuation l P)) :=
  ((Complex.continuous_re.tendsto _).comp ((g.anchor s (pair_inj w w)).const_mul (sign P))).sub
    ((g.anchor s w.1).norm.pow 2)

lemma Grows.clear (g : Grows J B₀ N₀) (w : Function.Injective P.pos) :
    ∀ᶠ i in J, ∀ T, anchorTime N₀ i ≤ T → Clear P (cell T (B₀ i).x (B₀ i).y) := by
  obtain ⟨y,M,h⟩ := g
  filter_upwards [h,y.eventually (clear_late w M)] with i b c
  exact c _ _ b

#print axioms Grows.comparable
#print axioms Grows.anchor
#print axioms Grows.variance
#print axioms Grows.clear

end YMCS.Marked.InfiniteBox.Cylinder
