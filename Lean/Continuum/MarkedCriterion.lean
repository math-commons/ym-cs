import MarkedLocal

/-! Exact separation of the one-point problem from the intrinsic moment problem. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}

abbrev ObsFn (n : ℕ) := Observation 1 n → ℂ
def Settles (f : ObsFn n) :=
  ∀ X ∈ separated n, ∃ z, Tendsto f (approach fieldNode X) (𝓝 z)

lemma settles_iff (f : ObsFn n) :
    Settles f ↔ ∃ F, Returns fieldNode f (separated n) F := by
  classical
  constructor
  · intro h
    have t (X : Samples n) : ∃ z, X ∈ separated n →
        Tendsto f (approach fieldNode X) (𝓝 z) := by
      by_cases v : X ∈ separated n
      · obtain ⟨z,b⟩ := h X v
        exact ⟨z,fun _ => b⟩
      exact ⟨0,fun w => (v w).elim⟩
    choose F b using t
    have q (X : Samples n) (l : X ∈ separated n) :=
      And.intro (field_samples (R := 1) one_pos X l) (b X l)
    exact ⟨F,continuous_returns _ _ _ _ q,q⟩
  rintro ⟨F,q⟩ X v
  exact ⟨F X,(q.2 X v).2⟩

lemma Settles.project {m : ℕ} {f : ObsFn m} (h : Settles f) (e : Fin m ↪ Fin n) :
    Settles (fun o => f (subObs o e)) := by
  intro X a
  let Y : Samples m := (X.1,X.2 ∘ e)
  have b : Y ∈ separated m := ⟨a.1,fun _ _ p => a.2 _ _ (e.injective.ne p)⟩
  obtain ⟨z,q⟩ := h Y b
  have s : Tendsto fieldNode (approach (fieldNode (R := 1)) X) (𝓝 (0,X)) := tendsto_comap
  have w : Tendsto (fun o => subObs o e) (approach fieldNode X) (approach fieldNode Y) := by
    apply tendsto_comap_iff.mpr
    exact s.fst_nhds.prodMk_nhds (s.snd_nhds.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr
      fun j => tendsto_pi_nhds.mp s.snd_nhds.snd_nhds (e j)))
  exact ⟨z,q.comp w⟩

lemma polynomial {f : ObsFn n} {M : Finset (Fin n) → ObsFn n} {v : Fin n → ObsFn n}
    (eq : ∀ o, f o = assemble 1 (fun s => M s o) (fun i => v i o))
    (m : ∀ s, Settles (M s)) (b : ∀ i, Settles (v i)) : Settles f := by
  intro X h
  choose A ha using fun s => m s X h
  choose B hb using fun i => b i X h
  exact ⟨assemble 1 A B,(assemble_limit tendsto_const_nhds ha hb).congr fun i => (eq i).symm⟩

def Differences (k : ℤ) :=
  ∀ n (p : Fin n → Label) (j : Fin n), Settles (fun o => diffRead k p o j)

lemma differences_of_fields (h : FixedTorusLimit 1 k 1) : Differences k := by
  intro m p j
  let e : Fin 1 ↪ Fin m := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  have w := ((settles_iff _).mpr (h.2.2 1 (fun _ => p j))).project e
  intro X hX
  obtain ⟨z,q⟩ := w X hX
  refine ⟨z,q.congr fun o => ?_⟩
  have b : 0 < beta 1 o.grid.a := by have := o.grid.pos; unfold beta; positivity
  have a := (positive_trace k o.grid.sides o.grid.counts _ b).2
  have nz : Z o.grid.sides (beta 1 o.grid.a) k ≠ 0 := by
    intro u
    rw [u,Complex.zero_re] at a
    exact lt_irrefl _ a
  simp only [reading,subObs,moment,Fintype.prod_unique,Function.comp_apply]
  exact single_eq _ _ _ _ nz

theorem intrinsic_criterion (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
    Differences k ∧ ∀ n (p : Fin n → Label), Settles (localRead k p) := by
  rw [fixed_iff_unit k hg hR]
  constructor
  · intro w
    have d := differences_of_fields w
    refine ⟨d,fun m p => polynomial (M := fun s o => reading 1 k (p ∘ slots s) (subObs o (slots s)))
      (v := fun i o => diffRead k p o i) (sub_local k p) ?_ (d m p)⟩
    exact fun s => ((settles_iff _).mpr (w.2.2 _ (p ∘ slots s))).project (slots s)
  rintro ⟨d,h⟩
  refine (Descent.fixed_iff_fields k one_pos one_pos).mpr fun m p => (settles_iff _).mp ?_
  refine polynomial (M := fun s o => localRead k (p ∘ slots s) (subObs o (slots s)))
    (v := fun i o => -diffRead k p o i) (sub_reading k p)
    (fun s => (h _ (p ∘ slots s)).project (slots s)) ?_
  intro j X a
  obtain ⟨z,v⟩ := d m p j X a
  exact ⟨-z,v.neg⟩

end YMCS.Marked
end
