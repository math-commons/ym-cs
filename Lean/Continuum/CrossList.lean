import CrossPair

/-!
# Fixed triples of side indices

Both transverse periods may be prescribed by two integers. We need
only arbitrarily short time lengths for each fixed transverse pair.
The three side counts stay in this class during the induction.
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

def sideIndex (i : ℕ) (a : ℝ) := 4*⌊(1/(i:ℝ))/a⌋₊+22

def Listed (w : α → Mesh 1) :=
  ∀ j, ∃ i : ℕ, 0 < i ∧ ∀ u, ((w u).sides j).val = sideIndex i (w u).a

lemma Listed.rotate (b : Listed w) : Listed (rotateGrid ∘ w) := fun j => b (cyc j)

lemma Listed.aux (b : Listed w) (h : L ∈ sizes) (r : 0 < 1/(q:ℝ)) :
    Listed (fun u => auxiliary h r (w u)) := by
  intro j
  by_cases g : j = 2
  · subst j
    have m : 0 < q := Nat.pos_of_ne_zero (by intro d; simp [d] at r)
    exact ⟨q,m,fun u => aux_count h r (w u)⟩
  obtain ⟨i,m,l⟩ := b j
  refine ⟨i,m,fun u => ?_⟩
  exact (congrArg Subtype.val (full_width (w u) _ g)).trans (l u)

def FixedPairs (k : ℤ) (δ : ℝ) :=
  ∀ i j : ℕ, 0 < i → 0 < j → ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    ∀ o : Mesh 1, o.a = a → PairBox q o → (o.sides 0).val = sideIndex i a →
      (o.sides 1).val = sideIndex j a →
      ‖signedIntegral k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * (C * a^8)

lemma fixed_of_grid (b : PairGrid k δ) : FixedPairs k δ := by
  intro _ _ _ _
  refine ((pair_bound_iff k δ).mpr b).mono fun q z => ?_
  obtain ⟨C,c⟩ := z
  exact ⟨C,c.mono fun _ y o g d _ _ => y o g d⟩

def Widths (k : ℤ) (H : Filter α) (v R : α → ℝ) :=
  ∀ {w : α → Mesh 1}, Listed w → AtSpacing v w → ∀ {L : Period} (h : L ∈ sizes),
    Tendsto w H (approach thermalNode L) →
    ∃ᶠ q : ℕ in atTop, ∀ r : 0 < 1/(q:ℝ), ∀ p : Label,
      Tendsto (fun u => (R u:ℂ)^2 * pairValue k p (auxiliary h r (w u))) H (𝓝 0)

theorem FixedPairs.widths (b : FixedPairs k δ) (t : Tendsto v H (schedule δ))
    (y : Tendsto R H (𝓝 0)) : Widths k H v R := by
  intro w l g L h f
  obtain ⟨i,d,u⟩ := l 0
  obtain ⟨j,e,z⟩ := l 1
  refine ((b i j d e).and_eventually (band_widths h)).mono fun q a r p => ?_
  obtain ⟨⟨C,c⟩,m⟩ := a
  have a' : Capped H (fun s => pairValue k p (auxiliary h r (w s))) := by
    refine ⟨8*C,?_⟩
    filter_upwards [t.eventually c,eventually_box h r (m r) f] with s A B
    let o := auxiliary h r (w s)
    have k₀ : o.a = v s := g s
    have k₁ : (o.sides 0).val = sideIndex i (v s) := by
      rw [← g s]
      exact (congrArg Subtype.val (full_width (w s) (1/(q:ℝ)) (by decide : (0:Axis) ≠ 2))).trans (u s)
    have k₂ : (o.sides 1).val = sideIndex j (v s) := by
      rw [← g s]
      exact (congrArg Subtype.val (full_width (w s) (1/(q:ℝ)) (by decide : (1:Axis) ≠ 2))).trans (z s)
    have e' := A o k₀ B k₁ k₂
    rw [← k₀] at e'
    exact (single_le_sum (f:=fun v => ‖pairValue k v o‖) (fun _ _ => norm_nonneg _)
      (mem_univ p)).trans ((signed_le k B C).mp e')
  have a'' := y.ofReal.pow 2
  rw [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at a''
  exact (a'.small a'').congr fun _ => mul_comm _ _


lemma Widths.at_aux (a : WordBudget k H v R (fun _ => True)) (b : Widths k H v R)
    (l : Listed w) (h : L ∈ sizes) (r : 0 < ρ) (g : AtSpacing v w)
    (t : Tendsto w H (approach thermalNode L)) (p : Label) :
    ∃ᶠ q : ℕ in atTop, NullAt k H R (fun u => auxiliary h r (w u)) p (1/(q:ℝ)) := by
  refine (b l g h t).mono ?_
  intro q y X d z x f i
  refine one_width (w:=fun u => auxiliary h r (w u)) (p:=p) a trivial d z (fun s => g s) f i ?_
  refine (y z p).congr fun u => ?_
  apply congrArg ((R u:ℂ)^2 * ·)
  change pairValue k p _ = pairValue k p (auxiliary d.1 z (auxiliary h r (w u)))
  refine pair_same k p (o:=auxiliary h z (w u)) (y:=auxiliary d.1 z (auxiliary h r (w u))) rfl ?_
  funext j
  by_cases e : j = 2
  · subst j
    exact Subtype.ext ((aux_count h z (w u)).trans (aux_count d.1 z (auxiliary h r (w u))).symm)
  exact (full_width (w u) (1/(q:ℝ)) e).trans ((full_width (w u) ρ e).symm.trans
    (full_width (auxiliary h r (w u)) (1/(q:ℝ)) e).symm)

def ListNull (k : ℤ) (H : Filter α) (v R : α → ℝ) (d : ℕ) (j : Axis) (p : Label) :=
  ∀ {n : ℕ} {X : Samples n}, 0 < n → Thin X d j → X ∈ separated n →
    ∀ {w : α → Mesh 1} {x : Marks w n}, Listed w → AtSpacing v w → x.Approaches H X →
      Tendsto (singleWord k R p x) H (𝓝 0)

lemma ListNull.cycle (b : ListNull k H v R d j (backLabel p)) :
    ListNull k H v R d (cyc j) p := by
  intro n X a c h w x l f t
  have u : (turned x).Approaches H (rotateData X) := (rotate_limit X).comp t
  refine (b a c (rotate_separated h) l.rotate (fun i => f i) u).congr fun i => ?_
  exact congrArg (fun z => ((R i:ℂ)^n)*z) (rotate_local k (fun _ => p) (x.obs i))


theorem listed_null (a : WordBudget k H v R (fun _ => True)) (b : Widths k H v R) (d : ℕ) :
    ∀ (j : Axis) (p : Label), ListNull k H v R d j p := by
  induction d with
  | zero =>
    intro j p n X c f
    have l := f {⟨0,c⟩} (by simp)
    simp at l
  | succ d ih =>
    have e (p : Label) : ListNull k H v R (d+1) 2 p := by
      intro n X c w' h w x l f t
      obtain ⟨i,y,z,v'⟩ := ((b l f h.1 (x.thermal t)).and_eventually
        ((eventually_gt_atTop (0:ℕ)).and (reciprocal_tends.eventually (ready_small h.1)))).exists
      have r : 0 < 1/(i:ℝ) := by positivity
      refine null_recenter_at a trivial h f t c r (v'.split (by simp)) ?_
      intro S s u
      rcases le_or_gt S.card 1 with m | m
      · obtain ⟨i',rfl⟩ := card_eq_one.mp (le_antisymm m (card_pos.mpr u))
        exact one_width a trivial h r f t i' (y r p)
      obtain ⟨j,g,E'⟩ := separates h s m
      let E := (Fintype.equivFin (Bool × S)).symm
      have q : 0 < Fintype.card (Bool × S) := by
        rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
        exact Nat.mul_pos (by decide) (card_pos.mpr u)
      obtain ⟨i',A,z',u'⟩ := ((Widths.at_aux a b l h.1 r f (x.thermal t) p).and_eventually
        ((eventually_gt_atTop (0:ℕ)).and
          (reciprocal_tends.eventually (Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds r))))).exists
      have r' : 0 < 1/(i':ℝ) := by positivity
      refine restore_at a trivial h r' u' A s f t ?_
      refine null_pad a trivial h r' u' s E g f t ?_
      intro D p' y'
      exact ih j p q (shifted_thin g E' E y' (w' S s) _)
        (shifted_clear h s j D g E (shorter_pos h.1 r'))
        (l.aux h.1 r') (fun i => f i) (duo_limit h.1 r' j p' E t t)
    intro j p
    fin_cases j
    · exact ListNull.cycle (j:=2) (e _)
    · exact ListNull.cycle (j:=0) (ListNull.cycle (j:=2) (e _))
    exact e p


lemma reference_listed (m : 0 < q) (g : ∀ u, (meshFor (v u)).a = v u) :
    Listed (smallCube (1/(q:ℝ)) ∘ v) := by
  intro j
  refine ⟨q,m,fun u => ?_⟩
  change 4*(⌊(1/(q:ℝ))/(v u)⌋₊ + 1)+18 = sideIndex q (meshFor (v u)).a
  rw [g,sideIndex]
  omega

theorem reference_of_fixed (a : RelativeCubes k δ (1/(q:ℝ))) (b : FixedPairs k δ) (m : 0 < q) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, cubeSize k (1/(q:ℝ)) t ≤ C := by
  refine reference_by_decay a ?_
  intro v R t g y u p
  refine cube_of_words (by positivity) p ?_ (t.mono_right inf_le_left)
  intro n X c h x z
  have s : Thin X n 2 := fun U _ => by simpa only [Fintype.card_fin] using card_le_univ U
  exact listed_null u (b.widths t y) n 2 p c s h (reference_listed m g) (fun i => g i) z

theorem fixed_criterion (k : ℤ) (p : 0 < δ) (m : 0 < q) :
    Bounds k ↔ FixedPairs k δ ∧ RelativeCubes k δ (1/(q:ℝ)) := by
  refine ⟨fun a => ⟨fixed_of_grid (grid_of_bounds a δ),relative_of_bounds a δ _⟩,?_⟩
  exact fun y => bounds_from_reference y.2 p (reference_of_fixed y.2 y.1 m)

theorem list_compactness (k : ℤ) (p : 0 < δ) (m : 0 < q) :
    PhysicalCompact k ↔ FixedPairs k.natAbs δ ∧ RelativeCubes k.natAbs δ (1/(q:ℝ)) := by
  rw [physical_of_bounds,fixed_criterion _ p m]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
