import CrossCollapse

/-!
# A common normalization for all the boxes at a given spacing

Uniform bounds for the normalized eight-point tests on arbitrarily
small cubes imply the corresponding bounds for every separated word.
The normalizing scalar can vary from one spacing to the next.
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

variable {v R : α → ℝ} {B : Label → Prop}
variable {J : Set Axis} {P : Fin n → Label}

def cubeSize (k : ℤ) (ρ a : ℝ) :=
  1 + ‖test k (Cyclic.diag 0) (smallCube ρ a)‖ + ‖test k mixed01 (smallCube ρ a)‖

lemma cubeSize_one (k : ℤ) (ρ a : ℝ) : 1 ≤ cubeSize k ρ a :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

lemma test_under_size (k : ℤ) (ρ a : ℝ) (p : Label) :
    ‖test k p (smallCube ρ a)‖ ≤ cubeSize k ρ a := by
  unfold cubeSize smallCube
  rcases two_labels k p (meshFor a) (⌊ρ/a⌋₊+1) with f|f
  · rw [f]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (norm_nonneg _))
  rw [f]
  exact le_add_of_nonneg_left (by positivity)

def ScaledCube (k : ℤ) (H : Filter α) (v R : α → ℝ) (ρ : ℝ) :=
  ∃ C : ℝ, ∀ᶠ u in H, |R u|^8 * cubeSize k ρ (v u) ≤ C

def ScaledCuts (k : ℤ) (H : Filter α) (v R : α → ℝ) (ρ : ℝ) (J : Set Axis) :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ReadyAxes ρ J X → ∀ {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w →
    x.Approaches H X → (∀ᶠ u in H, Locked J X x u ∧ EqualCounts ρ J (w u)) →
    Capped H (scaledWord k (fun u _ => R u) P x)

lemma scaled_step (p : 0 < ρ) (fresh : 2 ∉ J)
    (b : ScaledCuts k H v R ρ (nextAxes J)) : ScaledCuts k H v R ρ J := by
  intro n X P h d q w x g t z
  suffices a : Controlled H (flagged (fun _ => False) P univ)
      (scaledWord k (fun u _ => R u) P x) from a.1
  refine controlled_read h.1 p (q.split fresh) t fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  have f := b (rotate_separated (doubled_clear (shorter_pos h.1 p) (projected h s) e))
    (cut_pattern d s e _) (q.fold h.1 p e) (x:=foldedMarks x h.1 p e) (fun i => g i)
    (folded_limit h.1 p e t) (by
      filter_upwards [z,x.time_valid p t] with u l a
      exact ⟨lock_step fresh h.1 p s e u l.1 (fun i => (a i).2),counts_step h.1 p _ l.2⟩)
  have d' : Controlled H (flagged (fun _ => False) P S)
      (scaledWord k (fun u _ => R u) (rolled P e) (foldedMarks x h.1 p e)) := by
    refine ⟨f,?_⟩
    rintro ⟨i,_,r⟩
    exact r.elim
  exact (d'.constant _).congr (rolled_read (W:=fun u _ => R u) k h.1 p (fun _ _ => rfl) P x e)

lemma scaled_full (k : ℤ) (ρ : ℝ) (s : ScaledCube k H v R ρ) (p : Label)
    (g : AtSpacing v w) (t : Tendsto w H (approach thermalNode L))
    (b : ∀ᶠ u in H, EqualCounts ρ Set.univ (w u)) :
    ∃ C : ℝ, ∀ᶠ u in H, |R u|^8 * ‖test k p (w u)‖ ≤ C := by
  obtain ⟨C,c⟩ := s
  refine ⟨C,?_⟩
  filter_upwards [c,b,((spacing_right L).comp t).eventually seed_spacing] with u a y z
  have e : (w u).sides = (smallCube ρ (w u).a).sides :=
    funext fun i => Subtype.ext (y i (Set.mem_univ _))
  rw [test_same k p (y:=smallCube ρ (w u).a) z.symm e,g u]
  exact (mul_le_mul_of_nonneg_left (test_under_size k _ _ _) (by positivity)).trans a

lemma scaled_board {o : Mesh 1} {x : Site o.sides} (h : Interior x) (p : Label)
    {C D : ℝ} (d : D^8 * ‖read k p o x univ‖ ≤ C) (T : Finset Vertex) :
    ‖(D:ℂ)^T.card * read k p o x T‖ ≤ max 1 C ^ T.card := by
  have c : 1 ≤ max 1 C := le_max_left _ _
  have q : 0 ≤ max 1 C := zero_le_one.trans c
  have b := mul_le_mul_of_nonneg_left (chessboard_pow k p o x h T)
    (show 0 ≤ (|D|^T.card)^8 by positivity)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by positivity)
  rw [mul_pow]
  refine b.trans ?_
  rw [← pow_mul,mul_comm T.card,pow_mul,← mul_pow,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ D^8)]
  refine (pow_le_pow_left₀ (by positivity) (d.trans (le_max_right 1 C)) T.card).trans ?_
  exact le_self_pow₀ (one_le_pow₀ c) (by decide)

lemma scaled_cut_end (a : ScaledCube k H v R ρ) : ScaledCuts k H v R ρ Set.univ := by
  intro n X P h d _ w x g t b
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun _ => by simp [scaledWord,factorAt,local_empty]⟩
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero e⟩
  have z := b.mono fun _ v => v.1
  have f := fits_eventually h.1 (x.thermal t) (anchor X x i)
    (z.mono fun u v => (anchor_room i u v).1) (anchor_limit h.1 d i t z)
  obtain ⟨C,c⟩ := scaled_full k ρ a (P i) g (x.thermal t) (b.mono fun _ v => v.2)
  refine ⟨max 1 C ^ n,?_⟩
  filter_upwards [z,c,f] with u l m y
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ (R u)^8 by positivity)] at m
  have b' := scaled_board (k:=k) (o:=w u) (x:=anchor X x i u) (anchor_room i u l).2 (P i)
    ((mul_le_mul_of_nonneg_left (reduce_box k (P i) (w u) (anchor X x i u) y)
      (show 0 ≤ (R u)^8 by positivity)).trans m) (univ.image (code X))
  rw [card_image_of_injOn (code_inj h d).injOn,card_univ,Fintype.card_fin] at b'
  rw [scaledWord,factorAt,prod_const,card_univ,Fintype.card_fin,read_exact k h d i u l]
  exact b'


theorem budget_of_cubes (a : ∃ᶠ ρ in 𝓝[>] (0:ℝ), ScaledCube k H v R ρ) :
    WordBudget k H v R (fun _ => True) := by
  intro n X p _ h w x g t
  obtain ⟨ρ,b,r,q⟩ := (a.and_eventually ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
    self_mem_nhdsWithin).and (ready_small h.1))).exists
  have y : ScaledCuts k H v R ρ Set.univ := scaled_cut_end b
  rw [← three_axes] at y
  have c : ScaledCuts k H v R ρ (nextAxes (nextAxes ∅)) := scaled_step r
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) y
  have d : ScaledCuts k H v R ρ (nextAxes ∅) := scaled_step r
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) c
  rw [← single_word_eq]
  exact scaled_step r (J:=∅) (by simp) d h (initial_pattern h (fun _ => p)) q g t
    (Eventually.of_forall fun u => ⟨initial_lock h x u,fun _ z => False.elim z⟩)

lemma cube_of_words (r : 0 < ρ) (p : Label)
    (a : ∀ {n : ℕ} {X : Samples n}, 0 < n → X ∈ separated n →
      ∀ {x : Marks (smallCube ρ ∘ v) n}, x.Approaches H X →
        Tendsto (singleWord k R p x) H (𝓝 0))
    (t : Tendsto v H (𝓝[>] (0:ℝ))) :
    Tendsto (fun u => |R u|^8 * ‖test k p (smallCube ρ (v u))‖) H (𝓝 0) := by
  let e := (Fintype.equivFin Vertex).symm
  let L : Period := fun _ => 4*ρ
  let w := smallCube ρ ∘ v
  let x : Marks w (Fintype.card Vertex) := ⟨fun u i => site (endpoint (w u)) (e i),fun _ _ _ => 0⟩
  have h : L ∈ sizes := fun _ => mul_pos (by norm_num) r
  have y := (cube_limit r).comp t
  have z : x.Approaches H (vertices L e (fun _ => 1/8)) :=
    vertices_limit h e (fun u => endpoint (w u)) y (endpoint_limit h y)
  have b := a (Fin.pos (e.symm (fun _ => false)))
    (vertices_clear h e (d:=fun _ => 1/8) (fun _ => by norm_num)) z
  have d := b.norm
  rw [norm_zero] at d
  refine d.congr fun i => ?_
  rw [singleWord,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,← vertex_count,
    test,full_read k p _ _ e]
  rfl

lemma vanishing_cube (a : Invisible k H v R (fun _ => True)) (r : 0 < ρ) (p : Label)
    (t : Tendsto v H (𝓝[>] (0:ℝ))) (g : AtSpacing v (smallCube ρ ∘ v)) :
    Tendsto (fun u => |R u|^8 * ‖test k p (smallCube ρ (v u))‖) H (𝓝 0) := by
  refine cube_of_words r p ?_ t
  intro n X c h x z
  rw [← single_word_eq]
  exact a h (fun _ => p) g z ⟨0,c⟩ trivial

end YMCS.Marked.XJ.Match.Cross.Gram.Board
