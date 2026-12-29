import CrossCompare

/-!
# Changing the direction of a vanishing pair

For one insertion, exact centering is a contraction. This avoids an assumption
about the change of means. Use it after spreading a singleton in a different
direction. The argument works on all meshes and on closed lists of counts.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}
variable {v R : α → ℝ} {δ : ℝ} {q : ℕ}
variable {G : (α → Mesh 1) → Prop}

/-- For one factor the best subtraction in the reflected seminorm is the
mean on the measured rectangle. -/
theorem single_contraction (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (σ : ℝ) (p : Label) (i : Fin n) (t : x.Approaches H X) :
    ∀ᶠ u in H, amplitude k R h r p {i} x u ≤ liftedAmp k R X ρ σ p {i} x u := by
  let P := fun _ : Fin n => p
  filter_upwards [slice_early k h r P {i} t] with u e
  let o := w u
  let z := x.frontNode X ρ u i
  let F := foreign k X ρ σ P {i} x u
  have a : F = fun U => sliceValue k h r P {i} x false u U +
      rate (X:=X) k h r σ P o i := by
    funext U
    simp only [F,foreign,sliceValue,Match.piece,prod_singleton,Marks.twinMark,
      Bool.false_eq_true,if_false,adjust k h r]
    rfl
  have l : Early (edge_cut ρ o) F := by
    rw [a]
    exact ⟨e.1.add continuous_const,fun U => congrArg (· + _) (e.2 U)⟩
  have b : center (beta 1 o.a) k F = sliceValue k h r P {i} x false u := by
    have m := base_invariance (localList o P i) (beta_pos o).le k (shortShape σ o) z
    have q : F = (localList o P i).based (beta 1 o.a) k (shortShape σ o) z := by
      funext U
      simp only [F,foreign,prod_singleton]
      rfl
    rw [q,m,localList,LeafTest.curvature_eq]
    funext U
    simp only [sliceValue,Match.piece,prod_singleton,Marks.twinMark,
      Bool.false_eq_true,if_false]
    rfl
  have y := contract_center (beta_pos o).le k l
  rw [b] at y
  exact mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ |R u|^({i} : Finset _).card)

structure ClosedMeshes (G : (α → Mesh 1) → Prop) : Prop where
  turn : ∀ {w}, G w → G (rotateGrid ∘ w)
  shorten : ∀ {w}, G w → ∀ {L : Period} (h : L ∈ sizes) {q : ℕ} (r : 0 < 1/(q:ℝ)),
    G (fun u => auxiliary h r (w u))

lemma every_mesh : ClosedMeshes (α:=α) (fun _ => True) :=
  ⟨fun _ => trivial, by intros; trivial⟩

lemma listed_meshes : ClosedMeshes (α:=α) Listed :=
  ⟨fun l => l.rotate,by intro w l L h q r; exact l.aux h r⟩

def Direction (G : (α → Mesh 1) → Prop) (k : ℤ) (H : Filter α) (v R : α → ℝ)
    (j : Axis) (p : Label) :=
  ∀ {n : ℕ} {X : Samples n}, 0 < n → Thin X 1 j → X ∈ separated n →
    ∀ {w : α → Mesh 1} {x : Marks w n}, G w → AtSpacing v w → x.Approaches H X →
      Tendsto (singleWord k R p x) H (𝓝 0)

lemma Direction.rotate (g : ClosedMeshes G) (b : Direction G k H v R j (backLabel p)) :
    Direction G k H v R (cyc j) p := by
  intro n X a c h w x l f t
  have u : (turned x).Approaches H (rotateData X) := (rotate_limit X).comp t
  refine (b a c (rotate_separated h) (w:=rotateGrid ∘ w) (g.turn l) (fun i => f i) u).congr fun i => ?_
  exact congrArg (fun z => ((R i:ℂ)^n)*z) (rotate_local k (fun _ => p) (x.obs i))

def OneLeg (G : (α → Mesh 1) → Prop) (k : ℤ) (H : Filter α) (v R : α → ℝ) (p : Label) :=
  ∀ {n : ℕ} {X : Samples n} (h : X ∈ separated n) {ρ : ℝ} (r : 0 < ρ)
    {w : α → Mesh 1} {x : Marks w n}, G w → AtSpacing v w → x.Approaches H X →
      ∀ i, Tendsto (amplitude k R h.1 r p {i} x) H (𝓝 0)

theorem Direction.lateral (b : Direction G k H v R j p) (g : ClosedMeshes G)
    (a : WordBudget k H v R (fun _ => True)) (e : j ≠ 2) : OneLeg G k H v R p := by
  intro n X h ρ r w x l f t i
  obtain ⟨q,v',q'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (reciprocal_tends.eventually
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds r)))).exists
  have d : 0 < 1/(q:ℝ) := by positivity
  let E := (Fintype.equivFin (Bool × (↑({i} : Finset (Fin n))))).symm
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold amplitude normRP; positivity)
    (single_contraction k R h.1 r (1/(q:ℝ)) p i t) ?_
  refine null_pad a trivial h d q' (singleton_slice X i) E e f t ?_
  intro D v'' y
  exact b (Fin.pos (E.symm (false,⟨i,mem_singleton_self _⟩))) (pair_thin i e E y _)
    (shifted_clear h (singleton_slice X i) j D e E (shorter_pos h.1 d))
    (w:=fun u => auxiliary h.1 d (w u)) (g.shorten l h.1 d) (fun u => f u)
    (duo_limit h.1 d j v'' E t t)

theorem OneLeg.direction (b : OneLeg G k H v R p)
    (a : WordBudget k H v R (fun _ => True)) : Direction G k H v R 2 p := by
  intro n X c s h w x l f t
  refine null_recenter a trivial h f t c ?_
  intro ρ r S y z
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm (s S y) (card_pos.mpr z))
  exact b h r l f t i

theorem OneLeg.next (b : OneLeg G k H v R (backLabel p)) (g : ClosedMeshes G)
    (a : WordBudget k H v R (fun _ => True)) : OneLeg G k H v R p :=
  Direction.lateral (j:=cyc 2) (Direction.rotate g (OneLeg.direction b a)) g a (by decide)

lemma back_three (p : Label) : backLabel (backLabel (backLabel p)) = p := by
  fin_cases p <;> decide

theorem Direction.orbit (b : Direction G k H v R 2 p) (g : ClosedMeshes G)
    (a : WordBudget k H v R (fun _ => True)) {l : Label}
    (e : l = p ∨ l = backLabel p ∨ l = backLabel (backLabel p)) :
    OneLeg G k H v R l := by
  have c : Direction G k H v R 2 (backLabel (backLabel (backLabel p))) := by
    rw [back_three]
    exact b
  have d : OneLeg G k H v R (backLabel (backLabel p)) :=
    Direction.lateral (j:=cyc 2) (Direction.rotate g c) g a (by decide)
  have y : OneLeg G k H v R (backLabel p) := OneLeg.next d g a
  intro n X h
  rcases e with rfl|rfl|rfl
  · exact OneLeg.next y g a h
  · exact y h
  exact d h

/-- One half-period lag on each rectangle, in just one orientation.
The successful time indices may depend on the transverse family. -/
def DirectionTest (G : (α → Mesh 1) → Prop) (k : ℤ) (H : Filter α) (v R : α → ℝ)
    (p : Label) :=
  ∀ {w : α → Mesh 1}, G w → AtSpacing v w → ∀ {L : Period} (h : L ∈ sizes),
    Tendsto w H (approach thermalNode L) →
    ∃ᶠ q : ℕ in atTop, ∀ r : 0 < 1/(q:ℝ),
      Tendsto (fun u => (R u:ℂ)^2 * pairValue k p (auxiliary h r (w u))) H (𝓝 0)

theorem DirectionTest.thin (b : DirectionTest G k H v R p)
    (a : WordBudget k H v R (fun _ => True)) : Direction G k H v R 2 p := by
  intro n X c s h w x l f t
  obtain ⟨q,y,z,v'⟩ := ((b l f h.1 (x.thermal t)).and_eventually
    ((eventually_gt_atTop (0:ℕ)).and (reciprocal_tends.eventually (ready_small h.1)))).exists
  have r : 0 < 1/(q:ℝ) := by positivity
  refine null_recenter_at a trivial h f t c r (v'.split (by simp)) ?_
  intro S u m
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm (s S u) (card_pos.mpr m))
  exact one_width a trivial h r f t i (y r)

/-- One diagonal probe and one mixed probe suffice on the listed grids. -/
theorem two_directions (g : ClosedMeshes G)
    (a : WordBudget k H v R (fun _ => True))
    (b : DirectionTest G k H v R (Cyclic.diag 0))
    (c : DirectionTest G k H v R mixed01) (p : Label) : OneLeg G k H v R p := by
  obtain ⟨l,t,h⟩ := label_cases p
  intro n X m
  rcases t with rfl|rfl
  · exact Direction.orbit (DirectionTest.thin b a) g a h m
  exact Direction.orbit (DirectionTest.thin c a) g a h m

/-- In lattice units the mixed orbit is already known to vanish. -/
theorem one_diagonal (k : ℤ) (H : Filter α) (v : α → ℝ) :
    Collapse k H v ↔
      DirectionTest (fun _ => True) k H v (fun i => v i^3) (Cyclic.diag 0) := by
  have a : WordBudget k H v (fun i => v i^3) (fun _ => True) := microscopic_budget k H v
  constructor
  · intro b w _ f L h t
    have y : PoleTest k H v (fun i => v i^3) (fun _ => True) := (pole_iff_invisible (B:=fun _ => True) a (fun _ _ => trivial)).mpr
      ((collapse_iff ..).mp b)
    apply Eventually.frequently
    filter_upwards with q r
    exact y (p:=Cyclic.diag 0) trivial h r f t
  intro b
  have c : DirectionTest (fun _ => True) k H v (fun i => v i^3) mixed01 := by
    intro w _ f L h t
    have y : PoleTest k H v (fun i => v i^3) ShearLabel := (pole_iff_invisible (B:=ShearLabel) a
      (fun _ d => d.turn)).mpr (mixed_invisible k H v)
    apply Eventually.frequently
    filter_upwards with q r
    exact y (p:=mixed01) (by decide : (0:Axis) ≠ 1) h r f t
  have d : NullSingles k H v (fun i => v i^3) (fun _ => True) := by
    intro n X p _ h ρ r w x f t
    exact two_directions every_mesh a b c p h r trivial f t
  rw [collapse_iff]
  intro n X h P w x f t i _
  exact sector_null a d (fun _ _ => trivial) h P f t i trivial

end YMCS.Marked.XJ.Match.Cross.Gram.Board
