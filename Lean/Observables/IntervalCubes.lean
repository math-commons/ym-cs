import IntervalGrowth

/-!
# The short-period data themselves supply all the transfer estimates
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

open Cross Cross.Gram Cross.Gram.Board


lemma from_base (k : ℤ) (A : ℝ → ℕ+) (P : Fin n → Label) (o : Observation 1 n) :
    localRead k P o = ∑ T ∈ (univ : Finset (Fin n)).powerset,
      (∏ i ∈ univ \ T, -baseWord k A P {i} o) * baseWord k A P T o := by
  let J := localList o.grid P
  let β := beta 1 o.grid.a
  let F := fun i => (J i).based β k (Torus.cube (A o.grid.a)) (o.node i)
  have z := expand_moment β k univ (F:=F)
    (fun i => ((J i).cont _).sub continuous_const)
  unfold F J β at z
  simp only [base_invariance _ (beta_pos o.grid).le,localList,LeafTest.curvature_eq] at z
  simp only [baseWord,basedWord,moment,prod_singleton]
  have d : (fun i j : Fin n => Classical.propDecidable (i = j)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [d] at z
  exact z

theorem Known.center (a : Known k A X) (P : Fin n → Label) :
    ∃ z, Tendsto (localRead k P) (approach fieldNode X) (𝓝 z) := by
  choose b l using a P
  refine ⟨∑ T ∈ (univ : Finset (Fin n)).powerset,
      (∏ i ∈ univ \ T, -b {i}) * b T,?_⟩
  have g := tendsto_finsetSum (univ : Finset (Fin n)).powerset fun T _ =>
    (tendsto_finsetProd (univ \ T) fun i _ => (l {i}).neg).mul (l T)
  exact g.congr fun o => (from_base k A P o).symm

lemma BoxData.cube_cap (a : BoxData k A 8 b b b) (p : 0 < ρ) (m : 4*ρ < b)
    (l : Label) : Capped (𝓝[>] (0:ℝ)) (test k l ∘ smallCube ρ) := by
  let L : Period := fun _ => 4*ρ
  have h : L ∈ sizes := fun _ => by positivity
  let e := (Fintype.equivFin Vertex).symm
  have z := vertices_clear (d:=fun _ => 1/8) h e (fun _ => by norm_num)
  obtain ⟨c,v⟩ := (a _ vertex_count.le _ z m m m).center (fun _ => l)
  have w := Cross.Gram.Board.cube_limit p
  have u := vertices_limit (d:=fun _ => 1/8) h e (fun x => endpoint (smallCube ρ x))
    w (endpoint_limit h w)
  have r := (v.comp u).norm
  refine ⟨‖c‖+1,?_⟩
  filter_upwards [r.eventually (gt_mem_nhds (lt_add_one _))] with i q
  rw [Function.comp_apply,Board.test,full_read k l _ _ e]
  exact q.le

theorem BoxData.control (a : BoxData k A 8 b b b) (p : 0 < b) : SliceControl k := by
  apply (bounds_iff_control _).mp
  apply bounds_of_cubes
  have h : Tendsto (fun x : ℝ => 4*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 4
  apply Eventually.frequently
  filter_upwards [h.eventually (gt_mem_nhds p),self_mem_nhdsWithin] with ρ q r
  exact ⟨a.cube_cap r q _,a.cube_cap r q _⟩

def SmallBoxes (k : ℤ) :=
  ∀ n : ℕ, ∃ (b : ℝ) (A : ℝ → ℕ+), 0 < b ∧ BoxData k A n b b b

theorem SmallBoxes.full (a : SmallBoxes k) : SeparatedProducts k := by
  obtain ⟨_,_,p,y⟩ := a 8
  have c : SliceControl k := y.control p
  intro n _ P X h
  obtain ⟨_,_,d,v⟩ := a n
  exact (v.all c d d d h).center P

theorem small_suffices {g R : ℝ} (p : 0 < g) (q : 0 < R) (a : SmallBoxes k.natAbs) :
    FixedTorusLimit g k R :=
  Orbit.centered_suffices p q a.full

#print axioms from_base
#print axioms Known.center
#print axioms BoxData.cube_cap
#print axioms BoxData.control
#print axioms SmallBoxes.full
#print axioms small_suffices

end YMCS.Marked.XJ.Match.GapContinuation
