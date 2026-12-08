module

public import HardGapBarrier1.HadamardBFH.T2A_GoldenCompact
public import HardGapBarrier1.T1_GoldenUnitarity
public import HardGapBarrier1.HarperComb.T3B_HarperDecomp
public import HardGapBarrier1.S4_UniformHarperDisk
public import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrement
public import HardGapBarrier1.ShellLowerBound.T3D_ShellDischarge
public import HardGapBarrier1.SubHorizonRS2.T2B_RS2L1
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-!
# Verified Solutions Matching `Challenge.lean` Declaration-for-Declaration (`Solution.lean`)

Zero-`sorry` proofs of the four raw-Mathlib flagship analytic theorems in `Challenge.lean`,
relying exclusively on standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

set_option autoImplicit false

attribute [-instance] instCommCStarAlgebraComplex

open scoped BigOperators Classical Real Topology
open Complex MeasureTheory Real Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk
open HardGapBarrier1.ShellLowerBound
open HardGapBarrier1.SubHorizonRS2

namespace HardGapBarrier1.Headline

private lemma zerosIn_eq_raw (T₀ : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀} =
      Zeta23.zerosIn T₀ (2 * T₀) := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

theorem thm_hardgap_gonek_hejhal_moments :
    let w_lambda : ℝ → ℝ → ℝ := fun lam u =>
      u * Real.exp (-(lam * u)) *
        ∑' j : ℕ, ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) *
          (1 / (u + (j : ℝ)) - Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u))
    let HardGap : ℝ → ℝ → Prop := fun δ_gap T₀ =>
      0 < δ_gap ∧ δ_gap ≤ 1 / 2 ∧ 4 * Real.pi < T₀ ∧
        (∀ γ : ℝ, T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
          riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
          (analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)).toNat = 1 ∧
          deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
        (∀ γ₁ γ₂ : ℝ, T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
          riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0 →
          riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0 →
          2 * Real.pi * δ_gap / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁)
    ((∀ lam : ℝ, 0 < lam →
        Tendsto (fun u : ℝ => (w_lambda lam u - 1) / u) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.log (Real.exp (-lam) / (1 - Real.exp (-lam)) ^ 2)))) ∧
      Tendsto (fun u : ℝ => (w_lambda (2 * Real.log Real.goldenRatio) u - 1) / u)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ δ_gap : ℝ, 0 < δ_gap → δ_gap < 1 →
        (Real.log ((1 + δ_gap) / (1 - δ_gap)) = 2 * Real.log Real.goldenRatio ↔
          δ_gap = 1 / Real.sqrt 5)) ∧
      (∀ δ_gap : ℝ, 0 < δ_gap →
        ((1 - δ_gap) / (2 * δ_gap)) * (2 * Real.log Real.goldenRatio) +
          Real.log (1 / (1 - Real.exp (-(2 * Real.log Real.goldenRatio)))) =
            Real.log Real.goldenRatio / δ_gap) ∧
      (∀ A u : ℝ, 0 ≤ A → 0 < u → u ≤ 1 →
        Real.exp (A * u) * w_lambda (A + 2 * Real.log Real.goldenRatio) u ≤ 1)) ∧
    (∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∀ k c : ℝ, 0 < k → 0 < c →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
            RiemannHypothesis → HardGap δ_gap T₀ →
            c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
            (1 / T₀) * ∫ t in T₀..(2 * T₀),
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
              C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
    (∀ δ_gap c : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < c →
      ∃ C_unif : ℝ, 0 < C_unif ∧
        ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
          RiemannHypothesis → HardGap δ_gap T₀ →
          c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          (1 / T₀) * ∫ t in T₀..(2 * T₀),
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
            C_unif * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
    (∃ T_J : ℝ, Real.exp (Real.exp 2) < T_J ∧
      ∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
        ∀ k : ℝ, 0 < k →
          ∃ C_k : ℝ, 0 < C_k ∧
            ∀ T₀ : ℝ, T_J ≤ T₀ →
              RiemannHypothesis → HardGap δ_gap T₀ →
              ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                  T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀},
                ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
                C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)) := by
  refine ⟨⟨fun _ hlam => tendsto_w_lambda_slope_zero hlam,
      tendsto_w_lambda_slope_zero_golden,
      fun _ h0 h1 => lambda_star_eq_lambda_unit_iff_delta_crit h0 h1,
      fun _ hδ => C2_at_lambda_unit hδ,
      global_weight_unitarity_golden_all_A⟩,
    fun _ hδ0 hδ_half k c hk hc => hardgap_harper_I_neg_bound hδ0 hδ_half k c hk hc,
    fun _ _ hδ0 hδ_half hc => hardgap_harper_I_neg_bound_uniform_Icc_one_two hδ0 hδ_half hc,
    ⟨harperT0Min, harperT0Min_gt_ee2, fun _ hδ0 hδ_half k hk => by
      obtain ⟨C_k, hCk, hbound⟩ := hardgap_harper_J_neg_bound hδ0 hδ_half k hk
      refine ⟨C_k, hCk, fun T₀ hT₀ hRH hgap => ?_⟩
      rw [zerosIn_eq_raw]
      exact hbound T₀ hT₀ hRH hgap⟩⟩

theorem thm_subharmonic_disk_adversarial_and_uniform_cap :
    let HardGap : ℝ → ℝ → Prop := fun δ_gap T₀ =>
      0 < δ_gap ∧ δ_gap ≤ 1 / 2 ∧ 4 * Real.pi < T₀ ∧
        (∀ γ : ℝ, T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
          riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
          (analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)).toNat = 1 ∧
          deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
        (∀ γ₁ γ₂ : ℝ, T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
          riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0 →
          riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0 →
          2 * Real.pi * δ_gap / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁)
    let E_gap : ℝ → ℝ → Set ℝ := fun δ_gap T₀ =>
      {t : ℝ | T₀ ≤ t ∧ t ≤ 2 * T₀ ∧
        ∀ γ : ℝ, riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
          (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))) ≤ |t - γ|}
    (∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
        ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            (1 / T₀) * (∑ t ∈ B,
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
              C_disk * max (1 / α ^ 2) (2 / (α * Δ_M))) ∧
    (∀ δ_gap ε : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < ε →
      ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
        ∀ T₀ M : ℝ, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          Real.log T₀ *
              Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
            (∫ α in (1 / Real.log T₀)..(1 / 2),
              Real.sqrt ((1 / T₀) * ∑ t ∈ B,
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))) < ε) :=
  ⟨fun _ hδ0 hδ_half => subharmonic_disk_adversarial_bound_uncond hδ0 hδ_half,
   fun _ _ hδ0 hδ_half hε => subharmonic_disk_loss2_cap_uniform hδ0 hδ_half hε⟩

theorem thm_rh_log_chowla_and_mobius_shell_floor (hRH : RiemannHypothesis) :
    let shellPoly : ℝ → ℝ → ℝ → ℂ := fun X₁ X₂ t =>
      ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
    let shellEnergySmooth : ℝ → ℝ → ℝ := fun c₀ T₀ =>
      ∫ t in T₀..(2 * T₀),
        (1 / T₀) * max 0 (2 - 4 * |(t - T₀) / T₀ - 1 / 2|) *
          ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2
    let shellEnergyUnweighted : ℝ → ℝ → ℝ := fun c₀ T₀ =>
      (1 / T₀) * ∫ t in T₀..(2 * T₀),
        ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2
    (∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 * ω ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              |(∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊,
                  ((ArithmeticFunction.moebius n : ℝ) *
                    (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ)) /
                Real.log ω| ≤ ε) ∧
    (∀ c₀ : ℝ, 1 ≤ c₀ →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              (1 / 9 : ℝ) ≤ (1 / Real.log ω) * ∫ T₀ in (X / ω)..X, shellEnergySmooth c₀ T₀ / T₀ ∧
              ∃ T₀ ∈ Set.Icc (X / ω) X,
                (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ ∧
                (1 / 20 : ℝ) ≤ shellEnergyUnweighted c₀ T₀) := by
  refine ⟨fun _ hr _ hε => tao15_log_chowla_mu_rh hRH hr hε, fun c₀ hc₀ => ?_⟩
  obtain ⟨ω₁, hω₁, hhaar⟩ := haar_shell_energy_lower_bound_rh hRH hc₀
  obtain ⟨ω₂, hω₂, hpt⟩ := exists_shell_energy_ge_of_rh hRH hc₀
  refine ⟨max ω₁ ω₂, le_trans hω₁ (le_max_left _ _), fun ω hω => ?_⟩
  obtain ⟨X₁, hX₁, hhaarX⟩ := hhaar ω (le_trans (le_max_left _ _) hω)
  obtain ⟨X₂, hX₂, hptX⟩ := hpt ω (le_trans (le_max_right _ _) hω)
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  exact ⟨hhaarX X (le_trans (le_max_left _ _) hX), hptX X (le_trans (le_max_right _ _) hX)⟩

theorem thm_rh_subhorizon_pair_correlation_l1 :
    ∃ T_RS2 : ℝ, Real.exp (Real.exp 1) < T_RS2 ∧
      (RiemannHypothesis → ∀ T₀ : ℝ, T_RS2 ≤ T₀ →
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀}
        let X : ℝ := T₀ / Real.pi
        (∫ α in (0 : ℝ)..1,
          |(2 * Real.pi / (T₀ * Real.log X)) *
              (∑ᶠ ρ₁ ∈ zeros, ∑ᶠ ρ₂ ∈ zeros,
                (((analyticOrderAt riemannZeta ρ₁).toNat *
                  (analyticOrderAt riemannZeta ρ₂).toNat : ℕ) : ℝ) *
                  (Real.cos ((ρ₁.im - ρ₂.im) * Real.log (X ^ α)) *
                    (4 / (4 + (ρ₁.im - ρ₂.im) ^ 2)))) -
            X ^ (-(2 * α)) * Real.log X - α|) ≤ (16.5 : ℝ) / Real.log T₀) := by
  obtain ⟨T_RS2, hT_gt, hbound⟩ := rs2_l1_bound_from_RH
  refine ⟨T_RS2, hT_gt, fun hRH T₀ hT₀ => ?_⟩
  have h1 := hbound hRH 1 T₀ le_rfl hT₀
  have hfin : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀} : Set ℂ).Finite := by
    rw [zerosIn_eq_raw]
    exact Zeta23.zerosIn_finite T₀ (2 * T₀)
  have htofin : hfin.toFinset = dyadicZeros T₀ := by
    ext ρ
    simp [dyadicZeros, zerosIn_eq_raw]
  have hfn : ∀ α : ℝ,
      (2 * Real.pi / (T₀ * Real.log (T₀ / Real.pi))) *
          (∑ᶠ ρ₁ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
              T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀},
            ∑ᶠ ρ₂ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
              T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀},
              (((analyticOrderAt riemannZeta ρ₁).toNat *
                (analyticOrderAt riemannZeta ρ₂).toNat : ℕ) : ℝ) *
                (Real.cos ((ρ₁.im - ρ₂.im) * Real.log ((T₀ / Real.pi) ^ α)) *
                  (4 / (4 + (ρ₁.im - ρ₂.im) ^ 2)))) -
        (T₀ / Real.pi) ^ (-(2 * α)) * Real.log (T₀ / Real.pi) =
      F_Y_dyad 1 T₀ α := by
    intro α
    simp only [F_Y_dyad, F_dyad, F_raw, montgomeryW, Zeta23.zeroMult]
    congr 2
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, htofin]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, htofin]
  simpa only [hfn] using h1

end HardGapBarrier1.Headline
