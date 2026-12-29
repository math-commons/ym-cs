import TorusStressBandLock
/-! If a positive common exponent fails under finite rank, the signal is genuine at pairs with arbitrarily small separation within one fixed aspect ratio. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}
variable {S : Spectrum (rect P)} {d : ℕ}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {r : ℕ} {A : ℝ}
variable {μ ν ε B K : ℝ}

def closing (k : ℤ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ ν : ℝ, 0 < ν → ∃ᶠ B : ℝ in atTop,
    ∃ x ∈ Set.Icc B (K*B), ∃ y ∈ Set.Icc B (K*B),
      PositiveAt (cutFilter x y) (fun _ => cutSignal k) 1 ∧
      ¬SparseBound (cutFilter x y) (fun _ => cutSignal k) ν

lemma no_rate (h : closing k) : ¬ commonRate k := by
  obtain ⟨K,g,h⟩ := h
  rintro ⟨ν,a,f⟩
  obtain ⟨_,⟨_,i,_,j,_,e⟩,v⟩ := ((h ν a).and_eventually (f K g)).exists
  exact e (v _ i _ j)

lemma close_split (f : Replicas.Profile k P) (S : Spectrum (rect P)) (p : 0 < d)
    (a : 0 < μ) (v : largeSplit S z d μ) (r : ¬commonRate k) : closing k := by
  have w := mt (count_gives_gap f S a v) r
  unfold growing at w
  obtain ⟨K,h⟩ := not_forall.mp w
  obtain ⟨g,b⟩ := Classical.not_imp.mp h
  refine ⟨K,g,fun ν e => ?_⟩
  have o := (not_eventually.mp b).and_eventually
    ((v K g).and ((split_small a e d).and (eventually_ge_atTop 1)))
  refine o.mono fun B l => ?_
  obtain ⟨j,u,s,t⟩ := l
  push Not at j
  obtain ⟨x,m,y,n,q⟩ := j
  have i₁ := one_pos.trans_le (t.trans m.1)
  have i₂ := one_pos.trans_le (t.trans n.1)
  have c := S.heat _ _ i₁ i₂
  have m₁ := lt_of_not_ge (mt (kept_iff f S i₁ i₂).mpr q)
  have j := u _ m _ n
  have w₁ : Excited (S.L x y) (multiplicity (S.L x y)) :=
    ⟨(j.1 _ m₁).1,(counted c).2.1⟩
  have w₂ := cut_reads f i₁ i₂
  exact ⟨x,m,y,n,(w₂.excited c one_pos).mpr ⟨_,w₁⟩,fun h =>
    (inside_small j p t e s _ m₁).not_ge (((w₂.bound c).mp h) _ w₁)⟩

theorem closing_iff (c : Candidate 1 k P) (w : finiteRank P r) :
    closing k ↔ ¬commonRate k := by
  obtain ⟨h,f⟩ := relative_data c
  obtain ⟨S⟩ := spectra h.trace
  obtain ⟨z,d,μ,p,_,i,_,_,j⟩ := unit_result c w
  have v : largeSplit S z d μ := fun K g => (j S K g).2
  exact ⟨no_rate,close_split f S p i v⟩

end YMCS.Marked.Stress
end
