import MobileFold

/-!
# Free choice of the auxiliary cube at every bare cutoff

A compact interval of allowed physical radii may shrink between
experiments. Within an experiment its lower endpoint stays positive.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

variable {R : α → ℝ}


def FloatingCubes (k : ℤ) :=
  ∀ δ : ℝ, 0 < δ → ∃ b C : ℝ, 0 < b ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ r ∈ Set.Icc b δ, ‖test k (Cyclic.diag 0) (smallCube r a)‖ ≤ C ∧
      ‖test k mixed01 (smallCube r a)‖ ≤ C

lemma cap_ultra {f : α → ℂ}
    (d : ∀ U : Ultrafilter α, (U : Filter α) ≤ H → Capped (U : Filter α) f) :
    Capped H f := by
  by_contra h
  let g := fun u => ‖f u‖
  let W := H ⊓ comap g atTop
  have z : NeBot W := by
    unfold W
    rw [neBot_inf_comap_iff_map,inf_comm]
    apply atTop_basis.inf_neBot_iff.mpr
    intro M _ s hs
    have a : ∃ᶠ u in H, M < ‖f u‖ := by
      unfold Filter.Frequently
      exact fun v => h ⟨M,v.mono (fun _ b => le_of_not_gt b)⟩
    obtain ⟨u,y,b⟩ := (a.and_eventually (show ∀ᶠ u in H, g u ∈ s from hs)).exists
    exact ⟨g u,y.le,b⟩
  let U := Ultrafilter.of W
  have v : (U : Filter α) ≤ W := Ultrafilter.of_le _
  have t : Tendsto g (U : Filter α) atTop := tendsto_iff_comap.mpr (v.trans inf_le_right)
  obtain ⟨M,y⟩ := d U (v.trans inf_le_left)
  obtain ⟨u,c,b⟩ := (y.and (t.eventually (eventually_gt_atTop M))).exists
  exact c.not_gt b

lemma FloatingCubes.choose (g : FloatingCubes k) (U : Ultrafilter α)
    {A : α → ℝ} (v : Tendsto A (U : Filter α) (𝓝[>] 0)) {δ : ℝ} (e : 0 < δ) :
    ∃ ρ : ℝ, ρ ≤ δ ∧ ∃ R : α → ℝ, Tracking (U : Filter α) R ρ ∧
      CubeAt k (U : Filter α) A R := by
  obtain ⟨b,C,p,h⟩ := g δ e
  have w := v.eventually h
  let Good := fun (i : α) (r : ℝ) => r ∈ Set.Icc b δ ∧
    ‖test k (Cyclic.diag 0) (smallCube r (A i))‖ ≤ C ∧
    ‖test k mixed01 (smallCube r (A i))‖ ≤ C
  classical
  let R := fun i => if u : ∃ r, Good i r then u.choose else b
  have pr (i) : 0 < R i := by
    unfold R
    split
    next u => exact p.trans_le u.choose_spec.1.1
    exact p
  have q : ∀ᶠ i in (U : Filter α), Good i (R i) := by
    filter_upwards [w] with i t
    have x : ∃ r, Good i r := t
    rw [show R i = x.choose from dif_pos x]
    exact x.choose_spec
  have t : (Ultrafilter.map R U : Filter ℝ) ≤ 𝓟 (Set.Icc b δ) :=
    le_principal_iff.mpr (show ∀ᶠ i in (U : Filter α), R i ∈ Set.Icc b δ from
      q.mono fun _ x => x.1)
  obtain ⟨ρ,s,l⟩ := isCompact_Icc.ultrafilter_le_nhds _ t
  exact ⟨ρ,s.2,R,⟨p.trans_le s.1,pr,l⟩,⟨C,q.mono fun _ x => x.2.1⟩,
    ⟨C,q.mono fun _ x => x.2.2⟩⟩

theorem FloatingCubes.exact_cap (a : FloatingCubes k) : ExactCap k ∅ := by
  intro n X P h d α H w x t z
  apply cap_ultra
  intro U v
  have u : x.Approaches (U : Filter α) X := t.mono_left v
  obtain ⟨δ,e,m⟩ := Metric.mem_nhdsWithin_iff.mp (ready_small h.1)
  have y := (spacing_right X.1).comp (x.thermal u)
  obtain ⟨ρ,b,R,g,q⟩ := a.choose U y (half_pos e)
  have r : ReadyAxes ρ ∅ X := by
    apply m
    exact ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos g.pos]
              exact b.trans_lt (half_lt_self e),g.pos⟩
  exact q.empty g h d r u (fun i => rfl)
    ((z.filter_mono v).mono fun i j => ⟨j,fun _ f => False.elim f⟩)

theorem FloatingCubes.bounds (a : FloatingCubes k) : Bounds k := by
  intro n X h ρ p P S s α H w x t
  let e := (Fintype.equivFin (Bool × S)).symm
  have g := doubled_clear (shorter_pos h.1 p) (projected h s) e
  let b : Marks (fun u => auxiliary h.1 p (w u)) (Fintype.card (Bool × S)) :=
    ⟨fun u => (joined x x h.1 p e u).node,fun u => (joined x x h.1 p e u).turns⟩
  refine Gram.norm_of_joined h.1 p P x e ?_
  exact a.exact_cap g (initial_pattern g (fun i => P (e i).2.val))
    (x:=b) (joined_limit h.1 p e t t) (Eventually.of_forall (initial_lock g b))

theorem floating_iff (k : ℤ) : FloatingCubes k ↔ Bounds k := by
  refine ⟨FloatingCubes.bounds,?_⟩
  intro b δ e
  obtain ⟨⟨C,h⟩,⟨D,v⟩⟩ := cubes_of_bounds b e
  refine ⟨δ,max C D,e,?_⟩
  filter_upwards [h,v] with a u w
  exact ⟨δ,⟨le_rfl,le_rfl⟩,le_max_of_le_left u,le_max_of_le_right w⟩

theorem floating_compactness (k : ℤ) : PhysicalCompact k ↔ FloatingCubes k.natAbs := by
  rw [physical_of_bounds,floating_iff]

#print axioms cap_ultra
#print axioms FloatingCubes.choose
#print axioms FloatingCubes.exact_cap
#print axioms FloatingCubes.bounds
#print axioms floating_iff
#print axioms floating_compactness

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
