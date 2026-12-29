import MarginGrow

/-!
# Comparable sides and a definite fraction of physical separation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.Unpaired
open Shell.LocalPhase hiding pitch
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

variable {δ r u v t ρ : ℝ}

variable {c : ℝ}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile


def Balanced (X : Samples n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (∀ i, c < X.1 i ∧ X.1 i < 2*c) ∧ ClearAt X (pitch n * c / 4)

lemma Balanced.period_change (z : Balanced X) : ∀ᶠ L in 𝓝 X.1, Balanced (L,X.2) := by
  obtain ⟨c,p,t,a⟩ := z
  have j : ∀ᶠ L : Period in 𝓝 X.1, ∀ i, c < L i ∧ L i < 2*c := by
    rw [eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.tendsto.eventually (Ioo_mem_nhds (t i).1 (t i).2)
  filter_upwards [j,a.periods] with L h u
  exact ⟨c,p,h,u⟩

def BalancedGrids (l : ℕ+) (k : ℤ) (P : Fin n → Label) (b : ℝ) :=
  ∀ (M : Shape) (g : ∀ i, 2 ≤ (M i).val), ∀ F : ℝ, 0 < F →
    (∀ i, periods M F i < b) → ∀ A : Locations n,
    (periods M F,A) ∈ separated n → Balanced (periods M F,A) → GridValue l k P A g F

def NearCubes (l : ℕ+) (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∃ b, 0 < b ∧ BalancedGrids l k P b

lemma BalancedGrids.sampled (a : 1 < l.val) (p : 0 < F)
    (h : X ∈ separated n) (x : ∀ i, X.1 i < b)
    (v : BalancedGrids l k P b) (z : Balanced X) : Sampled l k P X F := by
  have u := stencil_periods a p h.1
  have d : ∀ᶠ j in atTop, ∀ i, periods (stencil l F X.1 j) (F*l.val^j) i < b := by
    rw [eventually_all]
    exact fun i => (tendsto_pi_nhds.mp u i).eventually (gt_mem_nhds (x i))
  refine (d.and (u.eventually z.period_change)).frequently.mono fun j r =>
    v _ (stencil_ge l F X.1 j) _ (by positivity) r.1 _
      (grid_clear h (by positivity) _) r.2

lemma balanced_vertices (e : Fin n ≃ Vertex) (d : 0 < t) :
    Balanced ((fun _ => t),corners e) := by
  refine ⟨3*t/4,by positivity,fun _ => ⟨by dsimp;linarith,by dsimp;linarith⟩,?_⟩
  intro i j v
  obtain ⟨a,h⟩ := Function.ne_iff.mp (e.injective.ne v)
  have x : circular (corners e i a - corners e j a) = 1/4 := by
    unfold corners
    have r : ⌊(3:ℝ)/4⌋ = 0 := Int.floor_eq_iff.mpr (by constructor <;> norm_num)
    have u : ⌊(-3:ℝ)/4⌋ = -1 := Int.floor_eq_iff.mpr (by constructor <;> norm_num)
    cases s : e i a <;> cases q : e j a <;> simp only [s,q,ne_eq] at h <;>
      first | exact (h trivial).elim | norm_num [circular,Int.fract,r,u,min_def]
  refine ⟨a,?_⟩
  change pitch n * (3*t/4) / 4 < circular (corners e i a - corners e j a) * t
  rw [x]
  have i : pitch n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  linarith only [d,mul_le_mul_of_nonneg_right i d.le]

lemma NearCubes.tower (o : Odd l.val) (a : NearCubes l k) (p : Label) :
    ∀ᶠ B : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      ‖Board.test k p (towerCube l n F)‖ ≤ C := by
  let e := (Fintype.equivFin Vertex).symm
  obtain ⟨b,x,y⟩ := a _ (show 2 ≤ Fintype.card Vertex by rw [vertex_count]; decide)
    (fun _ => p)
  filter_upwards [eventually_gt_atTop (88/b),eventually_gt_atTop (0:ℝ)] with B h h₀
  let Z := ℕ × (Set.Icc B (B*l.val) : Set ℝ)
  let f : Z → ℝ := fun i => i.2.val
  let W : Filter Z := comap Prod.fst atTop
  have g : Capped W (fun i => Board.test k p (towerCube l i.1 (f i))) := by
    apply cap_ultra
    intro U u
    have v : Tendsto (fun i : Z => i.1) (U : Filter Z) atTop := tendsto_iff_comap.mpr u
    have m : (Ultrafilter.map f U : Filter ℝ) ≤ 𝓟 (Set.Icc B (B*l.val)) :=
      le_principal_iff.mpr (show ∀ᶠ i in (U : Filter Z), f i ∈ Set.Icc B (B*l.val) from
        Eventually.of_forall fun i => i.2.property)
    obtain ⟨F,z,j⟩ := isCompact_Icc.ultrafilter_le_nhds _ m
    have ft : Tendsto f (U : Filter Z) (𝓝 F) := j
    have pos := h₀.trans_le z.1
    have d (i : Axis) : periods seed F i < b := by
      change 4/F*(22:ℝ) < b
      have c := (div_lt_iff₀ x).mp (h.trans_le z.1)
      field_simp
      linarith
    obtain ⟨c,q⟩ := y seed seed_big F pos d (corners e)
      (vertices_clear (d:=fun _ => 1/8) (periods_pos seed pos) e (fun _ => by norm_num))
      (balanced_vertices e (periods_pos seed pos 0))
    refine ⟨‖c‖+1,?_⟩
    filter_upwards [(q.comp (ft.prodMk v)).norm.eventually (gt_mem_nhds (lt_add_one _))] with i r
    rw [test_on_grid o k p e (f i,i.1)]
    exact r.le
  obtain ⟨C,t⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [eventually_comap.mp t] with n j F v
  exact j (n,⟨F,v⟩) rfl

theorem NearCubes.control (o : Odd l.val) (h : 1 < l.val) (a : NearCubes l k) :
    SliceControl k := by
  apply (bounds_iff_control _).mp
  apply (tower_iff k o h).mp
  apply Eventually.frequently
  filter_upwards [a.tower o (Cyclic.diag 0),a.tower o mixed01] with B d e
  obtain ⟨C,c⟩ := d
  obtain ⟨D,f⟩ := e
  refine ⟨max C D,?_⟩
  filter_upwards [c,f] with n z y F b
  exact ⟨le_max_of_le_left (z F b),le_max_of_le_right (y F b)⟩

#print axioms Balanced.period_change
#print axioms BalancedGrids.sampled
#print axioms balanced_vertices
#print axioms NearCubes.tower
#print axioms NearCubes.control

end YMCS.Marked.XJ.Match.Compatible
