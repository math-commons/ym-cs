import JointHistory

/-!
# Control of late changes suffices without comparison across input cutoffs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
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

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}


def LateControl (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ᶠ u in band F,
    ‖∑ i ∈ Ico j u.2, changeAt l τ k M A P u i‖ < ε

def StepControl (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∃ (e : ℕ → ℝ) (J : ℕ), Summable e ∧ ∀ᶠ u in band F, ∀ i : ℕ, J ≤ i → i < u.2 →
    ‖changeAt l τ k M A P u i‖ ≤ e i

lemma StepControl.late (h : StepControl l τ k M A P F) :
    LateControl l τ k M A P F := by
  obtain ⟨e,J,q,t⟩ := h
  intro ε p
  obtain ⟨d,m⟩ := Metric.cauchySeq_iff.mp q.hasSum.tendsto_sum_nat.cauchySeq ε p
  let j := max d J
  refine ⟨j,?_⟩
  filter_upwards [t,(show Tendsto Prod.snd (band F) atTop from tendsto_snd).eventually
    (eventually_ge_atTop j)] with u w r
  refine (norm_sum_le ..).trans_lt ((sum_le_sum (g:=e) (fun i hi => w i
    ((le_max_right _ _).trans (mem_Ico.mp hi).1) (mem_Ico.mp hi).2)).trans_lt ?_)
  rw [sum_Ico_eq_sub e r]
  have g := m u.2 ((le_max_left _ _).trans r) j (le_max_left _ _)
  rw [Real.dist_eq] at g
  exact (le_abs_self _).trans_lt g

lemma nearby_limit [H.NeBot] {Y : α → ℂ}
    (v : ∀ ε : ℝ, 0 < ε → ∃ (z : ℂ) (f : α → ℂ),
      Tendsto f H (𝓝 z) ∧ ∀ᶠ i in H, ‖Y i - f i‖ < ε) :
    ∃ z, Tendsto Y H (𝓝 z) := by
  apply (cauchy_iff_exists_le_nhds (l:=map Y H)).mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε e => ?_⟩
  have g : 0 < ε/4 := by positivity
  obtain ⟨z,f,a,b⟩ := v _ g
  refine ⟨Metric.ball z (ε/2),?_,fun x i y j => ?_⟩
  · change ∀ᶠ i in H, dist (Y i) z < ε/2
    filter_upwards [b,Metric.tendsto_nhds.mp a _ g] with i t m
    rw [← dist_eq_norm] at t
    linarith only [dist_triangle (Y i) (f i) z,t,m]
  rw [Metric.mem_ball] at i j
  linarith only [dist_triangle x z y,dist_comm z y,i,j]

theorem LateControl.grid (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val)
    (p : 0 < F) (y : ∀ i, periods M F i < min 1 V)
    (b : ∀ i, 2 ≤ (M i).val) (c : LateControl l τ k M A P F) :
    GridValue l k P A b F := by
  haveI : (band F).NeBot := by unfold band; infer_instance
  apply nearby_limit
  intro ε r
  obtain ⟨j,t⟩ := c ε r
  obtain ⟨z,q⟩ := fixed_stage g v p y A P j
  refine ⟨z,_,q,?_⟩
  filter_upwards [t,bare_stage a p b τ k A P,
    (show Tendsto Prod.snd (band F) atTop from tendsto_snd).eventually
      (eventually_ge_atTop j)] with u w d h
  unfold changeAt at w
  rw [sum_Ico_sub _ h,d] at w
  exact w

def LocalTests (T : (n : ℕ) → Shape → Locations n → (Fin n → Label) → ℝ → Prop) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∃ b, 0 < b ∧
    ∀ M : Shape, (∀ i, 2 ≤ (M i).val) → ∀ F : ℝ, 0 < F →
      (∀ i, periods M F i < b) → ∀ A : Locations n,
      (periods M F,A) ∈ separated n → T n M A P F

def LateTests (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  LocalTests (fun _ => LateControl l τ k)

def StepTests (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  LocalTests (fun _ => StepControl l τ k)

theorem StepTests.late (c : StepTests l τ k) : LateTests l τ k := by
  intro n r P
  obtain ⟨b,p,w⟩ := c n r P
  exact ⟨b,p,fun M g F f o A h => (w M g F f o A h).late⟩

theorem LateTests.small (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val)
    (c : LateTests l τ k) : SmallGrids l k := by
  intro n r P
  obtain ⟨b,d,y⟩ := c n r P
  refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
  intro M u F f h A z
  exact (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z).grid g v a f
    (fun i => (lt_min_iff.mp (h i)).2) u

theorem late_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      LateTests l τ k.natAbs → LateTests m τ k.natAbs →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := fixed_observation ht
  refine ⟨L,?_⟩
  intro l m o w a b e f r k c d g R p q
  obtain ⟨_,v,y⟩ := u l o a e k.natAbs
  obtain ⟨_,z,t⟩ := u m w b f k.natAbs
  exact (compatible_construction k p q (by omega) o (by omega) r).mpr
    ⟨c.small y v (by omega),d.small t z (by omega)⟩

#print axioms StepControl.late
#print axioms nearby_limit
#print axioms LateControl.grid
#print axioms StepTests.late
#print axioms LateTests.small
#print axioms late_construction

end YMCS.Marked.XJ.Match.Compatible
