import DiagonalTrack

/-!
# Joint removal of the lattice cutoff and the enclosing torus for all moving products
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}
variable {δ η : ℕ → ℝ}

def Refined (δ : ℕ → ℝ) (φ : Filter ι) (O : ι → Observation 1 m) :=
  ∀ᶠ i in φ, (O i).grid.a ≤ δ (indexBox (sizesOf O i))

theorem FineEnough.tracks (w : FineEnough l η δ) (p : Fin m → Label)
    (f : Refined δ φ O) (g : Escape φ (sizesOf O)) (h : Function.Injective ξ)
    (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) :
    ∀ᶠ i in φ, dist (Torus.reading 1 l p (O i))
      (physical l ⟨p,sites (O i)⟩ (sizesOf O i)) < η (indexBox (sizesOf O i)) := by
  filter_upwards [compact_track g h v,f,g.index.eventually (eventually_ge_atTop m)]
    with i u t q
  exact w.test _ _ q _ _ t u

theorem FineEnough.converges (w : FineEnough l η δ) (s : Scalar l r) (p : Fin m → Label)
    (e : Tendsto η atTop (𝓝 0)) (f : Refined δ φ O) (g : Comparable φ (sizesOf O))
    (h : Function.Injective ξ) (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) :
    Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  have t := moving_limit s p h g v
  have y := e.comp g.escape.index
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  filter_upwards [w.tracks p f g.escape h v,y.eventually (gt_mem_nhds (half_pos a)),
    Metric.tendsto_nhds.mp t _ (half_pos a)] with i u b c
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (u.trans b) c).trans_le (add_halves ε).le)

theorem joint_plane (s : Scalar l r) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    ∀ {m : ℕ} (p : Fin m → Label) {O : ι → Observation 1 m} {ξ : Locations m} {φ : Filter ι},
      Refined δ φ O → Comparable φ (sizesOf O) → Function.Injective ξ →
      Tendsto (fun i => sites (O i)) φ (𝓝 ξ) →
      Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨δ,w⟩ := choose_spacing l (fun n : ℕ => exp_pos (-(n:ℝ)))
  refine ⟨δ,w.pos,w.down,w.shrinks,?_⟩
  intro m p O ξ φ
  exact w.converges s p (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

#print axioms FineEnough.tracks
#print axioms FineEnough.converges
#print axioms joint_plane

end YMCS.Marked.InfiniteBox
