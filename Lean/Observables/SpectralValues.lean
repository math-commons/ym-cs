import SpectralCenter

/-!
# Realize the limiting curve by the box-centered lattice reading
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

variable {G : Ultrafilter α}
variable {F I : Finset (Fin n) → ℝ → ℂ}


lemma Curves.reading (h : X.1 ∈ sizes) (p : 0 < ρ) (z : Tendsto w H (approach thermalNode X.1))
    (a : Curves k X ρ P T (sideArm h z 0) (sideArm h z 1) M F)
    (R : Arm w H) {L : Period} (g : L ∈ sizes) (e : SameSpace w o)
    (v : Tendsto o H (approach thermalNode L))
    (r : ∀ᶠ i in H, M.len i + R.len i = lengthT (o i)) :
    Tendsto (localRead k P ∘ (Marks.transplant w o X).obs) H (𝓝 (recenter F R.size)) := by
  apply physical_recenter k ρ
  intro S
  refine ((a S).reaches R).congr' ?_
  filter_upwards [r,transplant_exact g k h p P S z v e] with i b₀ e₀
  refine Eq.trans ?_ e₀
  simp only [plain,onGrid,sideArm,(e i).1]
  rw [b₀,lengthT,(e i).2 0 (by decide),(e i).2 1 (by decide),identity_dim]

def LocalValue (k : ℤ) (P : Fin n → Label) (X : Samples n) :=
  ∃ c, Tendsto (localRead k P) (approach fieldNode X) (𝓝 c)

lemma Curves.short [H.NeBot] (h : X.1 ∈ sizes) (p : 0 < ρ)
    (z : Tendsto w H (approach thermalNode X.1))
    (a : Curves k X ρ P T (sideArm h z 0) (sideArm h z 1) M F)
    (q : 0 < t) (l : ∀ i, stamp X i < M.size+t)
    {c : ℂ} (m : Tendsto (localRead k P)
      (approach fieldNode (retime X (M.size+t))) (𝓝 c)) :
    recenter F t = c := by
  let R := gapArm (w:=w) ((spacing _).comp z) q
  let B := joinedArm M R
  have v := rectangle_limit (X:=X) h z B
  have e := space_rectangle h z B
  have d := transplant_retimed B.pos l h z v e
  refine tendsto_nhds_unique (a.reading h p z R (retime_pos h B.pos) e v ?_) (m.comp d)
  filter_upwards with i
  exact (max_eq_right (show 1 ≤ M.len i + R.len i by have := M.big i; omega)).symm

lemma Curves.long [H.NeBot] (c : SliceControl k) (h : X ∈ separated n) (p : 0 < ρ)
    (z : Tendsto w H (approach thermalNode X.1))
    (a : Curves k X ρ P T (sideArm h.1 z 0) (sideArm h.1 z 1) M F)
    (g : X.1 2 ≤ t) (l : M.size < t)
    (e : SameSpace w o) {y : Marks o n} (v : y.Approaches H (retime X t)) :
    Tendsto (localRead k P ∘ y.obs) H (𝓝 (recenter F (t-M.size))) := by
  have q := y.thermal v
  have u := (h.1 2).trans_le g
  have b : ∀ i, stamp X i < t := fun i => (stamp_lt h.1 i).trans_le g
  have d := transplant_retimed u b h.1 z q e
  have b₀ := same_grid c (retime_separated h u b) P v d
  obtain ⟨R,m⟩ := time_remainder M l e (period_at q 2) ((spacing _).comp z)
  have r := a.reading h.1 p z R (retime_pos h.1 u) e q m
  have s : R.size = t-M.size := by
    have j := (M.reaches.add R.reaches)
    have i : (fun i => (w i).a * (M.len i:ℝ) + (w i).a * (R.len i:ℝ)) =ᶠ[H]
        (fun i => (o i).a * ((o i).sides 2).val) := by
      filter_upwards [m] with i t
      rw [← mul_add,← Nat.cast_add,t,(e i).1]; rfl
    have z₀ : M.size+R.size = t := tendsto_nhds_unique_of_eventuallyEq j (period_at q 2) i
    linarith
  rw [← s]
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using b₀.add r

#print axioms Curves.reading
#print axioms Curves.short
#print axioms Curves.long

end YMCS.Marked.XJ.Match.GapContinuation
