import CrossRowSigns

/-!
# Separated factorization in lattice units

With the positive integral estimates, the diagonal means converge to
the deterministic center of the linear sources. The three mixed means
already vanish identically. The product statement includes order zero.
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
variable {G : (α → Mesh 1) → Prop}

variable {b : ℝ}

def meanLaw (k : ℤ) (H : Filter α) (v : α → ℝ) (p : Label) (c : ℂ) :=
  ∀ {w : α → Mesh 1} {L : Period}, AtSpacing v w → L ∈ sizes →
    Tendsto w H (approach thermalNode L) → ∀ y : ∀ u, Site (w u).sides,
      Tendsto (fun u => target (beta 1 (w u).a) k p (y u)) H (𝓝 c)

lemma rotation_mesh (a : Tendsto w H (approach thermalNode L)) :
    Tendsto (rotateGrid ∘ w) H (approach thermalNode (L ∘ cyc)) := by
  have t := tendsto_comap_iff.mp a
  exact tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp t.snd_nhds (cyc i)))

lemma meanLaw.next {c : ℂ} (a : meanLaw k H v (backLabel p) c) : meanLaw k H v p c := by
  intro w L g h t y
  have e : L ∘ cyc ∈ sizes := fun i => h (cyc i)
  refine (a (w:=rotateGrid ∘ w) (fun i => g i) e (rotation_mesh t)
    (fun u => rotateNode (y u))).congr fun i => ?_
  exact mean_rotate _ _ _ _

lemma mean_zero_axis (a : SourceTest k b H v) : meanLaw k H v (Cyclic.diag 0) b := by
  intro w L f h g y
  have c := actual_mean_limit h g (a f h g)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp c).congr fun i => ?_
  change (columnCenter k (w i) : ℂ) = _
  rw [columnCenter,Complex.conj_eq_iff_re.mp (target_real ..),target_const _ _ _ _ (y i)]

def bareMean (b : ℝ) (p : Label) : ℂ := if p.val.1 = p.val.2 then b else 0

theorem mean_from_source (a : SourceTest k b H v) (p : Label) :
    meanLaw k H v p (bareMean b p) := by
  intro w L f g u y
  by_cases e : p.val.1 = p.val.2
  · rw [bareMean,if_pos e]
    have h : p = Cyclic.diag p.val.1 := Subtype.ext (Prod.ext rfl e.symm)
    rw [h]
    have m : meanLaw k H v (Cyclic.diag 0) b := mean_zero_axis a
    have s : meanLaw k H v (Cyclic.diag 1) b := by
      apply meanLaw.next
      rw [show backLabel (Cyclic.diag 1) = Cyclic.diag 0 by decide]
      exact m
    have t : meanLaw k H v (Cyclic.diag 2) b := by
      apply meanLaw.next
      rw [show backLabel (Cyclic.diag 2) = Cyclic.diag 1 by decide]
      exact s
    generalize p.val.1 = i
    fin_cases i
    · exact m f g u y
    · exact s f g u y
    · exact t f g u y
  rw [bareMean,if_neg e]
  exact tendsto_const_nhds.congr fun i => (off_diag (beta 1 (w i).a) k (y i) p e).symm

lemma zero_word (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    centeredY k (P ∘ Marked.slots ∅) (subObs o (Marked.slots ∅)) = 1 := by
  unfold centeredY
  exact normalized (beta_pos o.grid).le k 1

theorem factor_error (a : Collapse k H v) (f : AtSpacing v w) (h : X ∈ separated n)
    (t : x.Approaches H X) (P : Fin n → Label) :
    Tendsto (fun u => plainY k P (x.obs u) - ∏ i, meanY k P (x.obs u) i) H (𝓝 0) := by
  let A := (univ : Finset (Fin n)).powerset
  let F := fun (S : Finset (Fin n)) (u : α) =>
    centeredY k (P ∘ Marked.slots S) (subObs (x.obs u) (Marked.slots S)) *
      ∏ i ∈ univ \ S, meanY k P (x.obs u) i
  have e (u : α) : (∑ S ∈ A.erase ∅, F S u) = plainY k P (x.obs u) - ∏ i, meanY k P (x.obs u) i := by
    rw [sum_erase_eq_sub (by simp [A] : (∅ : Finset (Fin n)) ∈ A),plain_eq,offset_expand]
    simp only [F,A,zero_word,one_mul,sdiff_empty]
  have l (S : Finset (Fin n)) (y : S ∈ A.erase ∅) : Tendsto (F S) H (𝓝 0) := by
    let j := Marked.slots S
    have b : (X.1,X.2 ∘ j) ∈ separated (Fintype.card S) :=
      ⟨h.1,fun _ _ d => h.2 _ _ (j.injective.ne d)⟩
    have m : 0 < Fintype.card S := by
      rw [Fintype.card_coe]
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp y).1)
    have q := a m b (P ∘ j) f (slice_approaches j t)
    have r := (Controlled.prod (univ \ S) (mean_cap k P h.1 t)).1
    exact (r.small q).congr fun _ => mul_comm _ _
  refine Tendsto.congr' (Eventually.of_forall e) ?_
  simpa only [sum_const_zero] using tendsto_finsetSum (A.erase ∅) l

theorem bare_factorization (a : PressureTest k b H v) (f : AtSpacing v w)
    (h : X ∈ separated n) (t : x.Approaches H X) (P : Fin n → Label) :
    Tendsto (fun u => plainY k P (x.obs u)) H (𝓝 (∏ i, bareMean b (P i))) := by
  have z (i : Fin n) : Tendsto (fun u => meanY k P (x.obs u) i) H (𝓝 (bareMean b (P i))) :=
    mean_from_source (sources_of_pressure a) (P i) f h.1 (x.thermal t) (fun u => x.loc u i)
  have w := (factor_error (collapse_of_pressure a) f h t P).add
    (tendsto_finsetProd univ (fun i _ => z i))
  simpa only [sub_add_cancel,zero_add] using w

end YMCS.Marked.XJ.Match.Cross.Gram.Board
