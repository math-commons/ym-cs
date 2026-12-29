import JointGrids

/-!
# Move the period to a compatible observation grid at an intermediate resolution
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


def align (l : ℕ+) (F : ℝ) (L : Period) (j : ℕ) (u : ℝ × ℕ) :=
  gridMesh l (stencil_ge l F L (min j u.2)) (rephase l (min j u.2) u)

lemma align_spacing (l : ℕ+) (F : ℝ) (L : Period) (j : ℕ) (u : ℝ × ℕ) :
    (align l F L j u).a = (meshFor (4/(u.1*l.val^u.2))).a := by
  simp only [align,gridMesh,rephase_inverse l (min_le_right j u.2)]

lemma align_period (a : 1 < l.val) (p : 0 < F) (L : Period) :
    ∀ᶠ u in band F, ∀ j : ℕ, lengths (align l F L j u) =
      fun i => (F/u.1)*periods (stencil l F L (min j u.2)) (F*l.val^(min j u.2)) i := by
  filter_upwards [(band_zero a p).eventually seed_spacing] with u y j
  funext i
  let r := min j u.2
  have h : r ≤ u.2 := min_le_right _ _
  rw [lengths,align_spacing,y,periods]
  change 4/(u.1*l.val^u.2) * (↑((stencil l F L r i).val*l.val^(u.2-r)):ℝ) =
    F/u.1 * (4/(F*l.val^r)*(stencil l F L r i).val)
  push_cast
  rw [show (l.val:ℝ)^u.2 = l.val^r * (l.val:ℝ)^(u.2-r) by
    rw [← pow_add,Nat.add_sub_of_le h]]
  field_simp

lemma align_limit (a : 1 < l.val) (p : 0 < F) (h : L ∈ sizes) :
    Tendsto (fun v : ℕ × (ℝ × ℕ) => align l F L v.1 v.2) (atTop ×ˢ band F)
      (approach thermalNode L) := by
  let J := (atTop : Filter ℕ) ×ˢ band F
  have f : Tendsto Prod.snd J (band F) := tendsto_snd
  have g := (band_zero a p).comp f
  have d : Tendsto (fun v => min v.1 v.2.2) J atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(show Tendsto Prod.fst J atTop from tendsto_fst).eventually
      (eventually_ge_atTop k),((show Tendsto Prod.snd (band F) atTop from tendsto_snd).comp f).eventually
        (eventually_ge_atTop k)] with v x y
    exact le_min x y
  have z : Tendsto (fun v => F/v.2.1) J (𝓝 1) := by
    have u := tendsto_const_nhds (x:=F) |>.div
      ((show Tendsto Prod.fst (band F) (𝓝 F) from tendsto_fst).comp f) p.ne'
    rwa [div_self p.ne'] at u
  refine tendsto_comap_iff.mpr (Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr fun i => ?_))
  · refine (tendsto_nhdsWithin_iff.mp g).1.congr' ?_
    filter_upwards [g.eventually seed_spacing] with v y
    exact y.symm.trans (align_spacing l F L v.1 v.2).symm
  have t := z.mul ((tendsto_pi_nhds.mp (stencil_periods a p h) i).comp d)
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [f.eventually (align_period a p L)] with v y
  exact congrFun (y v.1).symm i

def curve (k : ℤ) (P : Fin n → Label) (X : Samples n) (β : ℝ) :=
  preset k P X.1 X.2 (4/β)

def GridValue (l : ℕ+) (k : ℤ) (P : Fin n → Label) (A : Locations n)
    (g : ∀ i, 2 ≤ (M i).val) (F : ℝ) :=
  ∃ c, Tendsto (gridRead l k P A g) (band F) (𝓝 c)

/-- Only a cofinal set of output resolutions is needed. -/
def Sampled (l : ℕ+) (k : ℤ) (P : Fin n → Label) (X : Samples n) (F : ℝ) :=
  ∃ᶠ j : ℕ in atTop, GridValue l k P X.2 (stencil_ge l F X.1 j) (F*l.val^j)

lemma Sampled.limit (c : SliceControl k) (h : X ∈ separated n) (r : 0 < n)
    (a : 1 < l.val) (p : 0 < F) (m : Sampled l k P X F) :
    SettlesAt l (curve k P X) F := by
  let U := fun u : ℝ × ℕ => referenceBox X.1 (4/(u.1*l.val^u.2))
  let G := fun (j : ℕ) (u : ℝ × ℕ) => valueAt k X P (align l F X.1 j u)
  haveI : (band F).NeBot := by unfold band; infer_instance
  refine close_limit (H:=band F) (J:=atTop) (G:=G) ?_ ?_
  · have y : Tendsto (fun v : ℕ × (ℝ × ℕ) => U v.2) (atTop ×ˢ band F)
        (approach thermalNode X.1) :=
      ((reference_limit h.1).comp (band_zero a p)).comp tendsto_snd
    exact same_spacing c h r P y (align_limit a p h.1)
      (fun i => (align_spacing l F X.1 i.1 i.2).symm)
  refine m.mono fun j d => ?_
  obtain ⟨z,q⟩ := d
  refine ⟨z,(q.comp (rephase_limit l F j)).congr' ?_⟩
  filter_upwards [(show Tendsto Prod.snd (band F) atTop from tendsto_snd).eventually
    (eventually_ge_atTop j)] with u v
  simp only [Function.comp_apply,G,align,min_eq_left v]
  rfl

lemma at_mesh {z : ℂ} (c : SliceControl k) (h : X ∈ separated n) (r : 0 < n)
    (m : Tendsto (curve k P X) atTop (𝓝 z)) : LocalValue k P X := by
  let H := approach (fieldNode (R:=1)) X
  let U := (Observation.grid : Observation 1 n → Mesh 1)
  have v : Tendsto U H (approach thermalNode X.1) := grid_tends X
  have t := (spacing_right X.1).comp v
  have y : Tendsto (fun o => 4/(U o).a) H atTop :=
    by simpa only [Function.comp_def,div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp t).const_mul_atTop (by norm_num : (0:ℝ) < 4)
  have g := (nearby_boxes c h r P).comp
    (Tendsto.prodMk (tendsto_const_nhds (x:=X.1)) v)
  have d := (round_near c h P).comp
    (Tendsto.prodMk (tendsto_const_nhds (x:=X.2)) (show Tendsto id H H from tendsto_id))
  have l := (d.add g).add (m.comp y)
  rw [zero_add,zero_add] at l
  refine ⟨z,l.congr fun o => ?_⟩
  simp only [Function.comp_apply,curve,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0),
    U,sub_add_sub_cancel,sub_add_cancel,id]

open Torus.ObservationGrid Torus.Refinements YMCS.Depth

theorem compatible_value (c : SliceControl k) (h : X ∈ separated n) (r : 0 < n)
    (a : 1 < l.val) (b : 1 < m.val) (cop : Nat.Coprime l.val m.val)
    (v : ∀ F ∈ Set.Icc (1:ℝ) l.val, Sampled l k P X F)
    (u : Sampled m k P X 1) : LocalValue k P X := by
  obtain ⟨_,y⟩ := two_factors (D:=curve k P X) a b (coprime_logs b a cop.symm)
    (fun F f => (v F f).limit c h r a (zero_lt_one.trans_le f.1))
    (u.limit c h r b zero_lt_one)
  exact at_mesh c h r y

#print axioms align_spacing
#print axioms align_period
#print axioms align_limit
#print axioms Sampled.limit
#print axioms at_mesh
#print axioms compatible_value

end YMCS.Marked.XJ.Match.Compatible
