import SpectralSmall
import DepthBands

/-!
# Removing the refinement phase by comparison with one second sequence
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


def band (F : ℝ) : Filter (ℝ × ℕ) := 𝓝 F ×ˢ atTop

def SettlesAt (l : ℕ+) (D : ℝ → ℂ) (F : ℝ) :=
  ∃ z, Tendsto (fun u : ℝ × ℕ => D (u.1*l.val^u.2)) (band F) (𝓝 z)

lemma hits (a : 1 < l.val) (b : 1 < m.val)
    (e : Irrational (Real.log m.val / Real.log l.val))
    (p : 0 < F) {y : ℝ} (q : F < y) (i j : ℕ) :
    ∃ v d : ℕ, i ≤ v ∧ j ≤ d ∧ (m.val:ℝ)^v / l.val^d ∈ Set.Ioo F y := by
  have hl : 1 < (l.val:ℝ) := by exact_mod_cast a
  have hm : 1 < (m.val:ℝ) := by exact_mod_cast b
  obtain ⟨_,J,u⟩ := Depth.power_hits hl hm e p q
  obtain ⟨w,t⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hm).eventually
    (eventually_gt_atTop (y*l.val^j))).and ((eventually_ge_atTop i).and
      (eventually_ge_atTop J)) |>.exists
  obtain ⟨v,d,h,_,s⟩ := u w t.2.2
  refine ⟨v,d,t.2.1.trans h,?_,s⟩
  by_contra! r
  have g := (div_lt_iff₀ (show 0 < (l.val:ℝ)^d by positivity)).mp s.2
  exact t.1.not_ge ((pow_le_pow_right₀ hm.le h).trans (g.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le r.le) (p.trans q).le)))

lemma same_phase (a : 1 < l.val) (b : 1 < m.val)
    (e : Irrational (Real.log m.val / Real.log l.val)) (p : 0 < F) {z : ℂ}
    (v : SettlesAt l D F) (s : Tendsto (fun i : ℕ => D ((m.val:ℝ)^i)) atTop (𝓝 z)) :
    Tendsto (fun u : ℝ × ℕ => D (u.1*l.val^u.2)) (band F) (𝓝 z) := by
  obtain ⟨y,g⟩ := v
  suffices y = z by rwa [← this]
  by_contra q
  obtain ⟨A,u,B,w,d⟩ := nhds_basis_opens y |>.disjoint_iff (nhds_basis_opens z)
    |>.mp (disjoint_nhds_nhds.mpr q)
  obtain ⟨C,h,R,t,j⟩ := eventually_prod_iff.mp (g.eventually (u.2.mem_nhds u.1))
  obtain ⟨x,lx,r⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.filter_mono nhdsWithin_le_nhds)
  obtain ⟨i,h₀⟩ := eventually_atTop.1 (s.eventually (w.2.mem_nhds w.1))
  obtain ⟨i',h₁⟩ := eventually_atTop.1 t
  obtain ⟨v,d',k,f,c⟩ := hits a b e p lx i i'
  have x₀ := j (r c) (h₁ _ f)
  simp only [div_mul_cancel₀ _ (by positivity : (l.val:ℝ)^d' ≠ 0)] at x₀
  exact Set.disjoint_left.mp d x₀ (h₀ _ k)

lemma factor_all (a : 1 < l.val) :
    ∃ (F : ℝ → ℝ) (j : ℝ → ℕ), Tendsto j atTop atTop ∧
      ∀ᶠ x in atTop, F x ∈ Set.Icc (1:ℝ) l.val ∧ F x * l.val^j x = x := by
  have hl : 1 < (l.val:ℝ) := by exact_mod_cast a
  have y (x : ℝ) : ∃ f : ℝ, ∃ j : ℕ, f ∈ Set.Icc (1:ℝ) l.val ∧
      f*l.val^j = max 1 x := by
    obtain ⟨f,j,r,s,_,e⟩ := Depth.split_power hl one_pos (d:=0) (x:=max 1 x) (by simp)
    rw [one_mul] at s
    exact ⟨f,j,⟨r,s.le⟩,e⟩
  choose F j e using y
  refine ⟨F,j,tendsto_atTop.2 fun n => ?_,?_⟩
  · filter_upwards [eventually_gt_atTop ((l.val:ℝ)^(n+1))] with x t
    by_contra! h
    have c := (mul_le_mul_of_nonneg_right (e x).1.2
      (show 0 ≤ (l.val:ℝ)^j x by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le h.le) (by positivity))
    rw [pow_succ'] at t
    exact t.not_ge ((le_max_right (1:ℝ) x).trans ((e x).2.ge.trans c))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x t
  exact ⟨(e x).1,(e x).2.trans (max_eq_right t)⟩

theorem remove_phase (a : 1 < l.val) (b : 1 < m.val)
    (e : Irrational (Real.log m.val / Real.log l.val))
    (v : ∀ F ∈ Set.Icc (1:ℝ) l.val, SettlesAt l D F)
    {z : ℂ} (s : Tendsto (fun i : ℕ => D ((m.val:ℝ)^i)) atTop (𝓝 z)) :
    Tendsto D atTop (𝓝 z) := by
  obtain ⟨F,j,t,g⟩ := factor_all a
  rw [tendsto_iff_ultrafilter]
  intro U u
  have y : Set.Icc (1:ℝ) l.val ∈ U.map F := (g.mono fun _ x => x.1).filter_mono u
  obtain ⟨x,h,p⟩ := isCompact_Icc.ultrafilter_le_nhds' _ y
  have f : Tendsto F (U : Filter ℝ) (𝓝 x) := p
  have d := same_phase a b e (zero_lt_one.trans_le h.1) (v x h) s
  refine (d.comp (f.prodMk (t.mono_left u))).congr' ?_
  exact (g.filter_mono u).mono fun i r => congrArg D r.2

theorem two_factors (a : 1 < l.val) (b : 1 < m.val)
    (e : Irrational (Real.log m.val / Real.log l.val))
    (v : ∀ F ∈ Set.Icc (1:ℝ) l.val, SettlesAt l D F)
    (y : SettlesAt m D 1) : ∃ z, Tendsto D atTop (𝓝 z) := by
  obtain ⟨z,p⟩ := y
  refine ⟨z,remove_phase a b e v ?_⟩
  have q : Tendsto (fun i : ℕ => ((1:ℝ),i)) atTop (band 1) :=
    tendsto_const_nhds.prodMk tendsto_id
  exact (p.comp q).congr fun i => congrArg D (one_mul _)

#print axioms hits
#print axioms same_phase
#print axioms factor_all
#print axioms remove_phase
#print axioms two_factors

end YMCS.Marked.XJ.Match.Compatible
