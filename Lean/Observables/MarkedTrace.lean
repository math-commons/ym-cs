import MarkedExpansion

/-!
# Thermal expansions of the separated clover products on each fixed base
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

theorem fit_expansion (j : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t X Y) W) (x : 0 < X) (y : 0 < Y)
    (q : 0 < n) (b : Fits P n) (a : Clear (pair P P) (cell (length n) X Y))
    (c : ∀ T, length n < T → Clear P (cell T X Y)) :
    Expansion h (BoxControl.positive q) (torus l X Y P)
      (rp l X Y P (length n) * heatMass (fun t => Stress.rect Z₀ t X Y) W (length n)) := by
  apply expansion_of_gram
  intro I e u p z
  have v := exterior_kernel j (spatial x) (spatial y) b q a (log (W 0)) u p
    (fun i => c _ (lt_add_of_pos_right _ (p i))) z
  change ‖∑ i, z i * traceAt Z₀ X Y (log (W 0)) (length n+u i) *
    torus l X Y P (length n+u i)‖^2 ≤
    rp l X Y P (length n) * traceAt Z₀ X Y (log (W 0)) (length n) *
      (∑ i, ∑ k, conj (z i)*z k * traceAt Z₀ X Y (log (W 0)) (length n+u i+u k)).re at v
  simp_rw [traceAt_eq h] at v
  exact v

theorem marked_expansion (j : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t X Y) W) (x : 0 < X) (y : 0 < Y)
    (r : Separated X Y P) :
    ∀ᶠ n in atTop, ∃ q : 0 < length n, Expansion h q (torus l X Y P)
      (rp l X Y (shift P (offset P)) (length n) *
        heatMass (fun t => Stress.rect Z₀ t X Y) W (length n)) := by
  obtain ⟨L,k⟩ := eventually_atTop.mp ((r.clear x y).and (r.moved.1.clear x y))
  filter_upwards [eventually_gt_atTop 0,r.moved.fits,
    length_top.eventually ((r.moved.pair r.moved).clear x y),
    length_top.eventually (eventually_ge_atTop L)] with n a b c d
  obtain ⟨v,w,e⟩ := fit_expansion j h x y a b c (fun t u => (k t (d.trans u.le)).2)
  refine ⟨BoxControl.positive a,v,w,fun t u => ?_⟩
  rw [e t u]
  exact congrArg (_ * ·) (translation l (k t (d.trans u.le)).1 (offset P)).symm

#print axioms fit_expansion
#print axioms marked_expansion

end YMCS.Marked.InfiniteBox.Cylinder
