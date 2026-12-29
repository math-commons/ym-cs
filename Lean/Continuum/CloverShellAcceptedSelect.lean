import CloverShellAcceptedFit
/-! Both refinements have weighted signed rejection control and a common origin ratio, simultaneously with the relative comparison. -/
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
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}

set_option maxHeartbeats 600000 in
theorem signed_guarded (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (m₀ : ℕ+) (ρ W₀ : ℝ),
        Regime r.setup m₀ ρ ∧ 0 < W₀ ∧ ∀ a : ℝ, 0 < a →
        ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B : ℝ, ∀ M : Shape,
        ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
          ∀ F, B₁ ≤ F → F ≤ B → WindowSize a W₀ F M → ∀ n m : ℕ, d ≤ n → d ≤ m →
            ∀ q s : Mesh 1, q.sides = inputGrid l n M → s.sides = inputGrid l m M →
            beta 1 q.a = F*l.val^n → beta 1 s.a = F*l.val^m →
            ∃ (J I : Laws M) (C : Channel q.sides M) (D₂ : Channel s.sides M),
              ReadAt r.setup r.γ r.D M F n J ∧ ReadAt r.setup r.γ r.D M F m I ∧
              Chosen r.setup m₀ ρ n m F q s C D₂ J I ε ∧
              Guarded r.setup ρ F (initLaw q k) J C ∧
              Guarded r.setup ρ F (initLaw s k) I D₂ := by
  obtain ⟨L,u⟩ := signed_regime ht
  refine ⟨L,fun l o a h k => ?_⟩
  obtain ⟨r,_,_,m₀,ρ,tr,test,reg⟩ := u l o a h k
  obtain ⟨B₀,s⟩ := row_cap tr test
  obtain ⟨V₀,vol,pass⟩ := reg.recover_path tr
  obtain ⟨_,_,w⟩ := tr.budget
  refine ⟨r,m₀,ρ,min r.V V₀,reg,lt_min r.charges.1 vol,fun δ z => ?_⟩
  obtain ⟨_,_,y⟩ := r.charges.2.2.2 δ z
  obtain ⟨B₁,g₁⟩ := eventually_atTop.1 ((((y.and (eventually_ge_atTop B₀)).and
    (eventually_gt_atTop (0:ℝ))).and (reg.suitable z r.charges.1)).and (pass δ z))
  refine ⟨B₁,(g₁ B₁ le_rfl).1.1.2,fun B M ε e => ?_⟩
  have c := Forest.count_pos M
  obtain ⟨ξ,e₁,e₂,e₃⟩ := factor_room l ρ B ε reg.saving e
  have t := lt_min (half_pos e₁) zero_lt_one
  obtain ⟨d,b⟩ := s B M _ (div_pos t c)
  refine ⟨d,fun F f t₀ size n m x z q s Q S V W => ?_⟩
  obtain ⟨⟨⟨⟨valid,f₀⟩,_⟩,ok⟩,recv⟩ := g₁ F f
  have fpos := zero_lt_one.trans_le (r.setup.large.trans valid.1)
  have left : WindowSize δ r.V F M := ⟨size.1,size.2.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos fpos _).le)⟩
  have right : WindowSize δ V₀ F M := ⟨size.1,size.2.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_pos fpos _).le)⟩
  have H : SectionOn r.setup M := (valid.2.2 M left).1
  obtain ⟨_,good⟩ := ok _ left
  obtain ⟨J,_,a₁,v₁,r₁⟩ := recv _ right n
  obtain ⟨I,_,a₂,v₂,r₂⟩ := recv _ right m
  have j := a₁.read
  have i := a₂.read
  have v := b F f₀ t₀ n m x z a₁ a₂
  have g := j.anchored w
  have p := i.anchored w
  obtain ⟨C,c₁,h₁,w₁⟩ := fit_covered q Q V V good (covered_active H j r₁ g)
  obtain ⟨D₂,c₂,h₂,w₂⟩ := fit_covered s S W W good (covered_active H i r₂ p)
  refine ⟨J,I,C,D₂,j,i,choose_pair c₁ c₂ h₁ h₂ (mesh_proportional q Q V v₁)
    (mesh_proportional s S W v₂) ?_ e₁ e₂ (e₃ F t₀),w₁,w₂⟩
  intro U
  have e₀ := mul_div_cancel₀ (min (ξ/2) 1) c.ne'
  refine (relative_of_log H j i g p v (e₀.le.trans (min_le_right _ _)) U).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [e₀]
  linarith [min_le_left (ξ/2) (1:ℝ)]
end MarkFlow

end YMCS.Marked.Shell
end
