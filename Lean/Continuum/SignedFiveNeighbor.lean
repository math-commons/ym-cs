import SignedFiveCompare
/-! Every long odd time period differs by one lattice spacing from an even period. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


def prev (q : Mesh 1) : Mesh 1 :=
  {q with sides := fun i => ⟨max 2 ((q.sides i).val - if i = 2 then 1 else 0),by omega⟩
          counts := fun _ => le_max_left _ _}

lemma prev_other (q : Mesh 1) {j : Axis} (b : j ≠ 2) : ((prev q).sides j).val = (q.sides j).val := by
  change max 2 ((q.sides j).val - if j = 2 then 1 else 0) = _
  rw [if_neg b,Nat.sub_zero,max_eq_right (q.counts j)]

lemma prev_time (q : Mesh 1) (g : 2 < (q.sides 2).val) :
    ((prev q).sides 2).val + 1 = (q.sides 2).val := by
  change max 2 ((q.sides 2).val - if (2:Axis) = 2 then 1 else 0) + 1 = _
  rw [if_pos rfl]
  omega

lemma mesh_eq {q p : Mesh 1} (a : q.a = p.a) (b : q.ref = p.ref)
    (h : ∀ j, (q.sides j).val = (p.sides j).val) : q = p := by
  have t : q.sides = p.sides := funext fun j => PNat.eq (h j)
  cases q
  cases p
  simp only at a b t
  subst_vars
  rfl

lemma after_prev (q : Mesh 1) (g : 2 < (q.sides 2).val) : stretch (prev q) 1 = q := by
  refine mesh_eq rfl rfl fun j => ?_
  rw [stretch_len]
  by_cases d : j = 2
  · subst j
    rw [if_pos rfl]
    exact prev_time q g
  rw [if_neg d,add_zero,prev_other q d]

lemma prev_tends (h : L ∈ sizes) :
    Tendsto prev (approach thermalNode L) (approach thermalNode L) := by
  refine tendsto_comap_iff.mpr ((spacing L).prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_))
  have x := (physicalArm h i).reaches
  change Tendsto (fun q : Mesh 1 => q.a * ((q.sides i).val:ℝ)) _ (𝓝 (L i)) at x
  change Tendsto (fun q : Mesh 1 => q.a * (((prev q).sides i).val:ℝ)) _ (𝓝 (L i))
  by_cases b : i = 2
  · subst i
    have u := x.sub (spacing L)
    rw [sub_zero] at u
    refine u.congr' ?_
    have t := eventually_tall (r:=id) (spacing L) h
      (show Tendsto (fun q : Mesh 1 => lengths (id q)) (approach thermalNode L) (𝓝 L) from
        (tendsto_comap_iff.mp tendsto_id).snd_nhds) 3
    filter_upwards [t] with o g
    have j := congrArg (Nat.cast : ℕ → ℝ) (prev_time o (g 2))
    rw [Nat.cast_add,Nat.cast_one] at j
    rw [← j]
    ring
  simpa only [prev_other _ b] using x

lemma one_tiny (L : Period) : Tiny (approach thermalNode L) id (fun _ => 1) := by
  unfold Tiny
  simpa using spacing L

lemma next_narrow {w : Mesh 1 → ℕ} (a : narrow L w) :
    narrow L (fun q => w (stretch q 1)) := by
  unfold narrow at *
  exact a.comp (stretch_limit tendsto_id (one_tiny L))

end YMCS.Marked.Shell.LocalPhase
end
