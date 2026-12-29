import MobileStep

/-!
# A compactness test at variable side counts

Three cuts at one common, moving physical length reduce the estimate
to two centered readings on a single cube at each original spacing.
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

variable {A : α → ℝ} {J : Set Axis}

/-- Retain all physical spacings and the chosen radius while rotating
the box after each cut. -/
def MobileCap (k : ℤ) (H : Filter α) (A R : α → ℝ) (ρ : ℝ) (J : Set Axis) : Prop :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ReadyAxes ρ J X → ∀ {w : α → Mesh 1} {x : Marks w n},
    x.Approaches H X → (∀ i, (w i).a = A i) →
    (∀ᶠ u in H, Locked J X x u ∧ EqualCounts (R u) J (w u)) →
    Capped H (fun u => localRead k P (x.obs u))

def movingMarks (x : Marks w n) (h : X.1 ∈ sizes) (d : Tracking H R ρ)
    (e : Fin m ≃ Bool × S) :
    Marks (fun u => rotateGrid (auxiliary h (d.each u) (w u))) m where
  loc u := (foldedMarks x h (d.each u) e).loc u
  wind u := (foldedMarks x h (d.each u) e).wind u

lemma moving_lock (fresh : 2 ∉ J) (h : X.1 ∈ sizes) (d : Tracking H R ρ)
    (s : Slice X S) (e : Fin m ≃ Bool × S) (u : α) (v : Locked J X x u)
    (t : ∀ i, x.positions X (R u) u i 2 ≤ 2*blocks (R u) (w u)) :
    Locked (nextAxes J) (folded X h d.pos e) (movingMarks x h d e) u := by
  have g := lock_step fresh h (d.each u) s e u v t
  exact ⟨g.room,g.fixed,g.free⟩

lemma moving_step (d₀ : Tracking H R ρ) (fresh : 2 ∉ J)
    (b : MobileCap k H A R ρ (nextAxes J)) : MobileCap k H A R ρ J := by
  intro n X P h d q w x t a z
  refine d₀.cap_family_at h.1 t (q.split fresh) fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  refine d₀.norm_of_joined h.1 P x e ?_
  have h₁ : (movingMarks x h.1 d₀ e).Approaches H (folded X h.1 d₀.pos e) :=
    (rotate_limit _).comp (d₀.joined_limit h.1 e t t)
  have g := b (rotate_separated (doubled_clear (shorter_pos h.1 d₀.pos) (projected h s) e))
    (cut_pattern d s e _) (q.fold h.1 d₀.pos e) h₁ a (by
      filter_upwards [z,d₀.time_valid t] with u l f
      exact ⟨moving_lock fresh h.1 d₀ s e u l.1 (fun i => (f i).2),
        counts_step h.1 (d₀.each u) _ l.2⟩)
  obtain ⟨C,c⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [c] with u f
  exact (congrArg norm
    (rotate_local k (fun i => P (e i).2.val) (joined x x h.1 (d₀.each u) e u))).symm.le.trans f

def CubeAt (k : ℤ) (H : Filter α) (A R : α → ℝ) : Prop :=
  Capped H (fun i => test k (Cyclic.diag 0) (smallCube (R i) (A i))) ∧
  Capped H (fun i => test k mixed01 (smallCube (R i) (A i)))

lemma CubeAt.family (t : Tendsto w H (approach thermalNode L))
    (a : CubeAt k H A R) (p : Label) (v : ∀ i, (w i).a = A i)
    (g : ∀ᶠ i in H, EqualCounts (R i) Set.univ (w i)) :
    Capped H (fun i => test k p (w i)) := by
  obtain ⟨⟨B,c⟩,⟨C,d⟩⟩ := a
  have u := (spacing_right L).comp t
  refine ⟨max B C,?_⟩
  filter_upwards [g,c,d,u.eventually seed_spacing] with i b h l z
  have e : (w i).sides = (smallCube (R i) (A i)).sides := by
    rw [← v]
    exact funext fun j => Subtype.ext (b j (Set.mem_univ _))
  have f : (w i).a = (smallCube (R i) (A i)).a := by
    rw [← v]; exact z.symm
  rw [test_same k p f e]
  rcases two_labels k p (meshFor (A i)) (⌊R i/A i⌋₊+1) with y|y
  · exact (congrArg norm y).le.trans (le_max_of_le_left h)
  · exact (congrArg norm y).le.trans (le_max_of_le_right l)

theorem CubeAt.full (a : CubeAt k H A R) : MobileCap k H A R ρ Set.univ := by
  intro n X P h d _ w x t v b
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun i => by simp only [local_empty,norm_one,le_refl]⟩
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero e⟩
  have g := b.mono fun _ v => v.1
  have f := fits_eventually h.1 (x.thermal t) (anchor X x i)
    (g.mono fun u z => (anchor_room i u z).1) (anchor_limit h.1 d i t g)
  obtain ⟨C,c⟩ := a.family (x.thermal t) (P i) v (b.mono fun _ v => v.2)
  refine ⟨max 1 C,?_⟩
  filter_upwards [g,c,f] with u v z y
  rw [read_exact k h d i u v]
  exact (chessboard _ _ _ _ (anchor_room i u v).2 _).trans
    (max_le_max le_rfl ((reduce_box _ _ _ _ y).trans z))

theorem CubeAt.empty (a : CubeAt k H A R) (d : Tracking H R ρ) : MobileCap k H A R ρ ∅ := by
  have b : MobileCap k H A R ρ Set.univ := a.full
  rw [← three_axes] at b
  have c : MobileCap k H A R ρ (nextAxes (nextAxes ∅)) := moving_step d
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) b
  have l : MobileCap k H A R ρ (nextAxes ∅) := moving_step d
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) c
  intro n X P h p v w x t e u
  exact moving_step d (J:=∅) (by simp) l h p v (x:=x) t e u

#print axioms moving_lock
#print axioms moving_step
#print axioms CubeAt.family
#print axioms CubeAt.full
#print axioms CubeAt.empty

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
