import IntervalEarly

/-!
# Place a long empty interval in an arbitrary sequence of target meshes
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

variable {o : α → Mesh 1} {u v : ℝ}


lemma retime_split (h : X.1 ∈ sizes) (s : IsSplit X ρ) (y : X.1 2 ≤ t) :
    IsSplit (retime X t) ρ := by
  have a := (h 2).trans_le y
  have e (i : Fin n) : phaseOf (retime X t) i * t = stamp X i := by
    rw [time_phase h a ((stamp_lt h i).trans_le y),div_mul_cancel₀ _ a.ne']
  constructor
  · intro _ g
    obtain ⟨i,_,rfl⟩ := mem_image.mp g
    change phaseOf (retime X t) i * t + 4*ρ < t
    rw [e]
    exact (split_clearance s i).trans_le y
  intro _ g _ f l
  obtain ⟨i,_,rfl⟩ := mem_image.mp g
  obtain ⟨j,_,rfl⟩ := mem_image.mp f
  have q := mul_lt_mul_of_pos_right l a
  rw [e,e] at q
  change phaseOf (retime X t) i * t + 2*ρ < phaseOf (retime X t) j * t
  rw [e,e]
  exact s.2 _ (contains_phase X i) _ (contains_phase X j)
    (lt_of_mul_lt_mul_right q (h 2).le)

lemma time_remainder (M : Arm w H) (l : M.size < t) (x : SameSpace w o)
    (y : Tendsto (fun i => (o i).a * (lengthT (o i):ℝ)) H (𝓝 t))
    (a : Tendsto (fun i => (w i).a) H (𝓝 0)) :
    ∃ R : Arm w H, ∀ᶠ i in H, M.len i + R.len i = lengthT (o i) := by
  have q : Tendsto (fun i => (w i).a * (lengthT (o i):ℝ) -
      (w i).a*(M.len i:ℝ)) H (𝓝 (t-M.size)) :=
    (y.sub M.reaches).congr fun i => by rw [(x i).1]
  have b := a.mul_const 2
  rw [zero_mul] at b
  have d : ∀ᶠ i in H, M.len i + 2 ≤ lengthT (o i) := by
    filter_upwards [b.eventually_lt q (sub_pos.mpr l)] with i g
    have u : (M.len i:ℝ)+2 ≤ lengthT (o i) := by
      apply le_of_mul_le_mul_left _ (w i).pos
      linarith only [g]
    exact_mod_cast u
  refine ⟨⟨fun i => max 2 (lengthT (o i) - M.len i),fun _ => le_max_left _ _,_,
    sub_pos.mpr l,?_⟩,?_⟩
  · refine q.congr' ?_
    filter_upwards [d] with i g
    rw [max_eq_right (show 2 ≤ lengthT (o i) - M.len i by omega),
      Nat.cast_sub (by omega),mul_sub]
  filter_upwards [d] with i g
  omega

theorem long_borrow [H.NeBot] (a : BelowTime k A n (X.1 0) (X.1 1) b)
    (l : 1 ≤ n) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (d : X.1 2 < b) (z : Tendsto w H (approach thermalNode X.1))
    (v : SliceControl k) (y : X.1 2 ≤ t)
    (q : Tendsto o H (approach thermalNode (retime X t).1))
    (e : SameSpace w o) (P : Fin n → Label) (S : Finset (Fin n)) :
    ∃ c, Tendsto (borrowed k ρ P S (Marks.transplant w o X)) H (𝓝 c) := by
  have u : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,l⟩⟩
  obtain ⟨M,r,g⟩ := occupied_arm h p s u z
  have c := slab_control v h p s u z g P S
  obtain ⟨f,j⟩ := transfer_curve a l h p s d z r P S c
  obtain ⟨R,m⟩ := time_remainder M (t:=t) (by linarith only [r,p,y]) e
    (period_at q 2) c.small
  have ht := retime_pos h.1 ((h.1 2).trans_le y)
  refine ⟨_,(j.reaches R).congr' ?_⟩
  filter_upwards [m,transplant_exact ht k h.1 p P S z q e] with i b₀ e₀
  refine Eq.trans ?_ e₀
  simp only [plain,onGrid,sideArm,(e i).1]
  rw [b₀,lengthT,(e i).2 0 (by decide),(e i).2 1 (by decide),identity_dim]

lemma short_source (h : X.1 ∈ sizes)
    (q : Tendsto o H (approach thermalNode (retime X t).1)) :
    ∃ w, Tendsto w H (approach thermalNode X.1) ∧ SameSpace w o := by
  have p : Tendsto (fun i => (o i).a) H (𝓝 0) := (spacing _).comp q
  have d := box_limit h tendsto_const_nhds p
  let w := fun i => {o i with
    sides := fun j => if j = 2 then (boxed X.1 (o i)).sides 2 else (o i).sides j
    counts := by
      intro j
      split
      · exact (boxed X.1 (o i)).counts 2
      · exact (o i).counts j}
  refine ⟨w,?_,fun i => ⟨rfl,fun j g => if_neg g⟩⟩
  refine tendsto_comap_iff.mpr (p.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
  fin_cases j
  · exact period_at q 0
  · exact period_at q 1
  exact period_at d 2

lemma movement (a : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ)
    (s : IsSplit X ρ) (P : Fin n → Label) (S : Finset (Fin n))
    (v : x.Approaches H X) (z : y.Approaches H X) :
    Tendsto (fun i => borrowed k ρ P S x i - borrowed k ρ P S y i) H (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro B b
  exact borrowed_near (H:=B) a h p s P S (Tendsto.mono_left v b) (Tendsto.mono_left z b)

theorem prolong (v : SliceControl k) (a : BelowTime k A n (X.1 0) (X.1 1) b)
    (l : 1 ≤ n) (h : X ∈ separated n) (d : X.1 2 < b) (y : X.1 2 ≤ t) :
    Known k A (retime X t) := by
  let Y := retime X t
  have f : ∀ i, stamp X i < t := fun i => (stamp_lt h.1 i).trans_le y
  have g := retime_separated h ((h.1 2).trans_le y) f
  let H := approach (fieldNode (R:=1)) Y
  haveI : H.NeBot := field_samples one_pos Y g
  let o : Observation 1 n → Mesh 1 := Observation.grid
  let x : Marks o n := ⟨Observation.node,Observation.turns⟩
  have j : x.Approaches H Y := tendsto_id
  have q := x.thermal j
  obtain ⟨w,z,e⟩ := short_source (X:=X) (t:=t) h.1 q
  obtain ⟨ρ,p,s⟩ := choose_split (X:=X) h.1
  have o' := transplant_retimed ((h.1 2).trans_le y) f h.1 z q e
  have m : 4*ρ < b := by
    let i : Fin n := ⟨0,l⟩
    linarith only [stamp_nn h.1 i,split_clearance s i,d]
  intro P S
  refine return_base g.1 p (a.aux l g.1 p rfl rfl m) j P S ?_
  intro R
  obtain ⟨c,u⟩ := long_borrow a l h p s d z v y q e P R
  have r := (movement v g p (retime_split h.1 s y) P R j o').add u
  exact ⟨c,by simpa only [zero_add,sub_add_cancel] using r⟩

#print axioms retime_split
#print axioms time_remainder
#print axioms long_borrow
#print axioms short_source
#print axioms movement
#print axioms prolong

end YMCS.Marked.XJ.Match.GapContinuation
