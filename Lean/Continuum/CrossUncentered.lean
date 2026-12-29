import CrossWeighted

/-!
# No centering needed for the mixed decay theorem

Every term in the expansion either keeps a mixed insertion or contains
its zero mean. This also handles means from other boxes, provided the
other means stay bounded in lattice units.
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

variable {ι : Type} {P : Fin n → Label} {W : α → Label → ℂ} {B : Label → Prop}

def sliceMarks (x : Marks w n) (e : Fin m ↪ Fin n) : Marks w m :=
  ⟨fun u => x.loc u ∘ e,fun u => x.wind u ∘ e⟩

lemma slice_approaches (e : Fin m ↪ Fin n) (a : x.Approaches H X) :
    (sliceMarks x e).Approaches H (X.1,X.2 ∘ e) := by
  have s := tendsto_comap_iff.mp a
  apply tendsto_comap_iff.mpr
  exact s.fst_nhds.prodMk_nhds (s.snd_nhds.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr
    fun j => tendsto_pi_nhds.mp s.snd_nhds.snd_nhds (e j)))

/-- The bound includes coincident points. -/
theorem centered_cap (k : ℤ) (P : Fin n → Label) (h : X.1 ∈ sizes)
    (t : x.Approaches H X) : Capped H (fun u => centeredY k P (x.obs u)) := by
  obtain ⟨V,K,_,b⟩ := word_hot k P h 0
  refine ⟨|K| * 4^(3*n),?_⟩
  filter_upwards [t.eventually b] with u z
  have l := z.value _ (cell_in _)
  rw [← curve_read] at l
  have m : (w u).a * scaleCount (w u) ≤ 4 :=
    (le_div_iff₀ (count_positive (w u))).mp (step_bound (w u))
  have f := (w u).pos
  have g := count_positive (w u)
  rw [centered_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (x.obs u).grid.pos.le _)]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (w u).a^(3*n))).trans ?_
  change (w u).a^(3*n) * (K * scaleCount (w u)^(3*n)) ≤ _
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (mul_nonneg f.le g.le) m _)
    (by positivity) (abs_nonneg _)

def meanY (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (i : Fin n) :=
  target (beta 1 o.grid.a) k (P i) (o.node i)

def offsetY (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (v : Fin n → ℂ) :=
  expectation (beta 1 o.grid.a) k (fun U => ∏ i, (Y (beta 1 o.grid.a) U (o.node i) (P i) -
    meanY k P o i + v i))

def plainY (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :=
  expectation (beta 1 o.grid.a) k (fun U => ∏ i, Y (beta 1 o.grid.a) U (o.node i) (P i))

lemma plain_eq (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    plainY k P o = offsetY k P o (meanY k P o) := by
  simp only [offsetY,sub_add_cancel,plainY]

lemma offset_expand (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) (v : Fin n → ℂ) :
    offsetY k P o v = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      centeredY k (P ∘ Marked.slots S) (subObs o (Marked.slots S)) * ∏ i ∈ univ \ S, v i := by
  let F := fun i U => Y (beta 1 o.grid.a) U (o.node i) (P i) - meanY k P o i
  have b := Marked.add_const F (fun _ => (Y_continuous ..).sub continuous_const)
    (fun i => -v i) (beta 1 o.grid.a) k
  simp only [assemble,Complex.ofReal_one,one_pow,mul_one,neg_neg,sub_neg_eq_add] at b
  exact b

lemma mean_cap (k : ℤ) (P : Fin n → Label) (h : X.1 ∈ sizes)
    (t : x.Approaches H X) (i : Fin n) :
    Controlled H (ShearLabel (P i)) (fun u => meanY k P (x.obs u) i) := by
  obtain ⟨A,_,c⟩ := signed_centers k h
  refine ⟨⟨A,((x.thermal t).eventually c).mono fun u g => g _ _⟩,fun z => ?_⟩
  exact tendsto_const_nhds.congr fun _ => (off_diag _ _ _ _ z).symm

theorem plain_cap (k : ℤ) (P : Fin n → Label) (h : X.1 ∈ sizes)
    (t : x.Approaches H X) : Capped H (fun u => plainY k P (x.obs u)) := by
  have v (S : Finset (Fin n)) :=
    cap_product (centered_cap k (P ∘ Marked.slots S) (X:=(X.1,X.2 ∘ Marked.slots S)) h
      (slice_approaches (Marked.slots S) t))
      (Capped.prod (univ \ S) (fun i => (mean_cap k P h t i).1))
  simp only [plain_eq,offset_expand]
  exact Capped.sum _ v

lemma slots_flag (S : Finset (Fin n)) (P : Fin n → Label) (i : Fin n) (h : i ∈ S)
    (z : ShearLabel (P i)) : ∃ j, ShearLabel ((P ∘ Marked.slots S) j) := by
  refine ⟨(Fintype.equivFin S) ⟨i,h⟩,?_⟩
  simpa only [Function.comp_apply,Marked.slots,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply] using z

theorem offset_decay (k : ℤ) (P : Fin n → Label) (i : Fin n) (z : ShearLabel (P i))
    (h : X ∈ separated n) (t : x.Approaches H X) {v : α → Fin n → ℂ}
    (c : ∀ j, Controlled H (ShearLabel (P j)) (fun u => v u j)) :
    Tendsto (fun u => offsetY k P (x.obs u) (v u)) H (𝓝 0) := by
  have b (S : Finset (Fin n)) :
      Controlled H (∃ l, ShearLabel ((P ∘ Marked.slots S) l))
        (fun u => centeredY k (P ∘ Marked.slots S) (subObs (x.obs u) (Marked.slots S))) := by
    let e := Marked.slots S
    have a : (X.1,X.2 ∘ e) ∈ separated (Fintype.card S) :=
      ⟨h.1,fun _ _ p => h.2 _ _ (e.injective.ne p)⟩
    have f := slice_approaches e t
    have d (u : α) : subObs (x.obs u) e = (sliceMarks x e).obs u := rfl
    simp only [← show e = Marked.slots S from rfl,d]
    refine ⟨centered_cap k (P ∘ e) (X:=(X.1,X.2 ∘ e)) h.1 f,?_⟩
    rintro ⟨l,g⟩
    exact mixed_decay k (P ∘ e) l g a f
  have g (S : Finset (Fin n)) := ((b S).mul (Controlled.prod (univ \ S) c)).weaken
    (c:=True) (fun _ => by
      by_cases a : i ∈ S
      · exact Or.inl (slots_flag S P i a z)
      exact Or.inr ⟨i,mem_sdiff.mpr ⟨mem_univ _,a⟩,z⟩)
  simp only [offset_expand]
  exact (Controlled.sum univ.powerset g).2 trivial

theorem plain_decay (k : ℤ) (P : Fin n → Label) (i : Fin n) (z : ShearLabel (P i))
    (h : X ∈ separated n) (t : x.Approaches H X) :
    Tendsto (fun u => plainY k P (x.obs u)) H (𝓝 0) := by
  simp only [plain_eq]
  exact offset_decay k P i z h t (mean_cap k P h.1 t)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
