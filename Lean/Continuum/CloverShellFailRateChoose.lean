import CloverShellFailRateInstall
/-! Joint signed comparison and eligibility on all sufficiently deep compatible meshes, with the same channels for every insertion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

theorem signed_eligible (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (m₀ : ℕ+) (ρ : ℝ),
        Regime r.setup m₀ ρ ∧ ∀ a : ℝ, 0 < a →
        ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B : ℝ, ∀ M : Shape,
        ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
          ∀ F, B₁ ≤ F → F ≤ B → WindowSize a r.V F M → ∀ n m : ℕ, d ≤ n → d ≤ m →
            ∀ q s : Mesh 1, q.sides = inputGrid l n M → s.sides = inputGrid l m M →
            beta 1 q.a = F*l.val^n → beta 1 s.a = F*l.val^m →
            ∃ (J I : Laws M) (C : Channel q.sides M) (D₂ : Channel s.sides M),
              ReadAt r.setup r.γ r.D M F n J ∧ ReadAt r.setup r.γ r.D M F m I ∧
              Active r.setup C (beta 1 q.a) J ∧ Active r.setup D₂ (beta 1 s.a) I ∧
              Eligible r.setup m₀ ρ n F q J C ∧ Eligible r.setup m₀ ρ m F s I D₂ ∧
              Relative r.setup J I ε ∧ LayerBoth r.setup q s C D₂ J I ε := by
  obtain ⟨L,u⟩ := signed_regime ht
  refine ⟨L,fun l o a h k => ?_⟩
  obtain ⟨r,_,_,m₀,ρ,tr,test,reg⟩ := u l o a h k
  obtain ⟨B₀,s⟩ := guided_cap ht tr test
  obtain ⟨_,_,w⟩ := tr.budget
  refine ⟨r,m₀,ρ,reg,fun δ z => ?_⟩
  obtain ⟨_,_,y⟩ := r.charges.2.2.2 δ z
  obtain ⟨B₁,g₁⟩ := eventually_atTop.1 (((y.and (eventually_ge_atTop B₀)).and
    (eventually_gt_atTop (0:ℝ))).and (reg.suitable z r.charges.1))
  refine ⟨B₁,(g₁ B₁ le_rfl).1.2,fun B M ε e => ?_⟩
  have c := Forest.count_pos M
  have t := lt_min (half_pos e) zero_lt_one
  obtain ⟨d,b⟩ := s B M _ (div_pos t c)
  refine ⟨d,fun F f t₀ size n m x z q s Q S V W => ?_⟩
  obtain ⟨⟨⟨valid,f₀⟩,_⟩,ok⟩ := g₁ F f
  have H : SectionOn r.setup M := (valid.2.2 M size).1
  obtain ⟨tall,good⟩ := ok _ size
  obtain ⟨J,I,j,i,r₁,r₂,v⟩ := b F f₀ t₀ tall n m x z
  have g := j.anchored w
  have p := i.anchored w
  obtain ⟨C,c₁,h₁⟩ := fit_route q Q V V good (guided_active H j r₁ g)
  obtain ⟨D₂,c₂,h₂⟩ := fit_route s S W W good (guided_active H i r₂ p)
  suffices r₀ : Relative r.setup J I ε from
    ⟨J,I,C,D₂,j,i,c₁,c₂,h₁,h₂,r₀,both_layers c₁ c₂ r₀⟩
  intro U
  have e₀ := mul_div_cancel₀ (min (ε/2) 1) c.ne'
  refine (relative_of_log H j i g p v (e₀.le.trans (min_le_right _ _)) U).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [e₀]
  linarith [min_le_left (ε/2) (1:ℝ)]
end MarkFlow

end YMCS.Marked.Shell
end
