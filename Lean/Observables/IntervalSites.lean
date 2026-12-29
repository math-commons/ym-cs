import IntervalTimes

/-!
# Absolute time coordinates on a moving lattice
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1}

lemma transplant_retimed (p : 0 < t) (l : ∀ i, stamp X i < t) (h : X.1 ∈ sizes) (v : Tendsto w H (approach thermalNode X.1))
    (z : Tendsto o H (approach thermalNode (retime X t).1)) (e : SameSpace w o) :
    (Marks.transplant w o X).Approaches H (retime X t) := by
  have u₀ := tendsto_comap_iff.mp z
  refine tendsto_comap_iff.mpr (u₀.fst_nhds.prodMk_nhds (u₀.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  by_cases q : j = 2
  · subst j
    have b := ticks_limit v (show 0 ≤ phaseOf X i from Int.fract_nonneg _)
    have a := period_at z 2
    have f := (b.div a p.ne').add_const (⌊X.2 i 2⌋:ℝ)
    refine f.congr' ?_
    filter_upwards [b.eventually_lt a (l i)] with u l
    rw [(e u).1] at l
    have g : ticks (w u) (phaseOf X i) < ((o u).sides 2).val := by
      exact_mod_cast lt_of_mul_lt_mul_left l (o u).pos.le
    simp only [Marks.obs,Marks.transplant,Pi.div_apply,if_true,ZMod.val_natCast_of_lt g,
      (e u).1,mul_div_mul_left _ _ (o u).pos.ne']
  simpa only [Marks.transplant,Marks.model,if_neg q,Marks.obs,rounded,Torus.sample,retime] using
    (Marks.model o (retime X t)).sample_at (Marks.model_limit (retime_pos h p) z) i j

lemma transplant_exact (d : L ∈ sizes) (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (v : Tendsto w H (approach thermalNode X.1))
    (z : Tendsto o H (approach thermalNode L)) (e : SameSpace w o) :
    ∀ᶠ u in H, onGrid o k (commonTest k X ρ P S w) u =
      borrowed k ρ P S (Marks.transplant w o X) u := by
  filter_upwards [z.eventually (wide_eventually d),
    (shorter h p v).eventually (wide_eventually (shorter_pos h p))] with u a b
  change Wide (shortShape ρ (w u)) at b
  let shift := clockStep (o u).sides ((blocks ρ (w u):ℤ)+4)
  rw [borrowed,based_move _ _ _ _ _ _ shift]
  unfold onGrid commonTest basedWord moment
  apply congrArg (expectation _ _)
  funext U
  unfold pullTest stringTest clusterPort
  have y : ∀ i ∈ S, phaseOf X i ∈ phases X := fun i _ => contains_phase _ _
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to y
    (fun i => (localList (o u) P i).based (beta 1 (o u).a) k (shortShape ρ (o u))
      ((Marks.transplant w o X).loc u i + shift) U))
  apply prod_congr rfl
  intro j _
  unfold cluster
  apply prod_congr rfl
  intro i g
  obtain ⟨_,rfl⟩ := mem_filter.mp g
  rw [LeafTest.port_field _ b a,transplant_address e,same_short e,(e u).1]
  rfl

lemma space_rectangle (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L))
    (R : Arm w H) :
    SameSpace w (rectangle R (sideArm h v 0) (sideArm h v 1)) := by
  intro i
  refine ⟨rfl,fun j d => ?_⟩
  have g (e : Axis) : Torus.Bridge.Chart.length ((w i).sides e).val = (w i).sides e :=
    Subtype.ext (max_eq_right ((w i).sides e).pos)
  fin_cases j
  · exact (g 0).symm
  · exact (g 1).symm
  exact (d rfl).elim

lemma rectangle_limit (h : X.1 ∈ sizes) (v : Tendsto w H (approach thermalNode X.1))
    (R : Arm w H) :
    Tendsto (rectangle R (sideArm h v 0) (sideArm h v 1)) H
      (approach thermalNode (retime X R.size).1) := by
  have d : (retime X R.size).1 = rect_size R (sideArm h v 0) (sideArm h v 1) := by
    funext j
    fin_cases j <;> rfl
  rw [d]
  exact rect_limit _ _ _ ((spacing _).comp v)

/-- The integer width can be padded at exceptional coarse spacings. -/
lemma occupied_arm (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (u : (phases X).Nonempty) (v : Tendsto w H (approach thermalNode X.1)) :
    ∃ M : Arm w H, M.size = X.1 2 - 2*ρ ∧
      ∀ᶠ i in H, M.len i = blankSpace ρ (w i) := by
  obtain ⟨j,g⟩ := u
  have l := s.1 j g
  have a : 0 < X.1 2 - 2*ρ := by
    linarith only [l,mul_nonneg (phase_range g).1 (h.1 2).le,p]
  have b := occupied_limit v p s ⟨j,g⟩
  have z := ((spacing _).comp v).mul_const 2
  rw [zero_mul] at z
  have e : ∀ᶠ i in H, max 2 (blankSpace ρ (w i)) = blankSpace ρ (w i) := by
    filter_upwards [z.eventually_lt b a] with i d
    apply max_eq_right
    exact_mod_cast (lt_of_mul_lt_mul_left d (w i).pos.le).le
  exact ⟨⟨_,fun _ => le_max_left _ _,_,a,b.congr'
    (e.mono fun i t => congrArg (fun j : ℕ => (w i).a * j) t.symm)⟩,rfl,e⟩

lemma slab_control (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ)
    (s : IsSplit X ρ) (u : (phases X).Nonempty) (v : Tendsto w H (approach thermalNode X.1))
    (e : ∀ᶠ i in H, M.len i = blankSpace ρ (w i))
    (P : Fin n → Label) (S : Finset (Fin n)) :
    Control k (sideArm h.1 v 2) (sideArm h.1 v 0) (sideArm h.1 v 1) M
      (commonTest k X ρ P S w) := by
  obtain ⟨D,l⟩ := common_bound a h p s u P S v
  refine ⟨(spacing _).comp v,D,?_⟩
  filter_upwards [e,l] with i q b
  rw [q]
  exact b

#print axioms transplant_retimed
#print axioms transplant_exact
#print axioms space_rectangle
#print axioms rectangle_limit
#print axioms occupied_arm
#print axioms slab_control

end YMCS.Marked.XJ.Match.GapContinuation
