module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.GoldenRatio

public section

/-!
# Hard-Gap Gonek–Hejhal Negative Moments, Subharmonic-Disk Bounds, Möbius Shell Floor, and Sub-Horizon Pair Correlation (`Challenge.lean`)

Four self-contained flagship analytic number theory theorems stated **directly in canonical
Mathlib primitives** (`RiemannHypothesis`, `riemannZeta`, `deriv`, `analyticOrderAt`,
`ArithmeticFunction.moebius`, `Real.goldenRatio`, `MeasureTheory.integral`, `Finset.sum`,
`finsum`, `tsum`) with **zero custom definitions** in the statement surface.

## Modeling Conventions

- **Simple-zero `δ_gap`-Hard-Gap condition on `[T₀ / 2, 3 * T₀]`:** Every critical-line zero
  `1/2 + i γ` of `riemannZeta` in `[T₀ / 2, 3 * T₀]` is simple (`(analyticOrderAt riemannZeta ρ).toNat = 1`
  and `deriv riemannZeta ρ ≠ 0`), and any two distinct critical-line zeros `1/2 + i γ₁`,
  `1/2 + i γ₂` in `[T₀ / 2, 3 * T₀]` with `γ₁ < γ₂` satisfy
  `2 * Real.pi * δ_gap / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁`.
- **Nontrivial zeros and multiplicities:** Nontrivial zeros in `(T₀, 2 T₀]` are expressed directly as
  `{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀}`, weighted by
  `(analyticOrderAt riemannZeta ρ).toNat` via `finsum` (`∑ᶠ`), which agrees with finite summation
  because the zero set in any bounded ordinate window is finite.
- **Standalone analytic scope:** All four declarations are pure theorems about `riemannZeta`,
  `deriv riemannZeta`, and `ArithmeticFunction.moebius` with zero model-realization predicates.
  The companion `v1.0.0` repository (`syz51/hardgap-gonek-hejhal-barrier1`) additionally formalizes
  the block-phase spectral operator theory (Theorem 1.7, Proposition 3.2, and the unified bridge
  contradiction Theorem 1.11).

## Sources

- Y. Sun, *Hard-Gap Gonek–Hejhal Negative Moments and RH-Only Closure of Uncorrelated Block-Phase
  Pair-Correlation Models*, Zenodo Preprint (`v1.0.0`, 8 December 2026),
  `doi:10.5281/zenodo.24965522` (Concept DOI `10.5281/zenodo.24965521`).
- T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*,
  *Forum of Mathematics, Pi* **4** (2016), e8 (`doi:10.1017/fmp.2016.6`, `arXiv:1509.05422v4`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Real Topology
open Complex MeasureTheory Real Set Filter

namespace HardGapBarrier1.Headline

/-- **Theorem 1 (Golden-Ratio Weight-Unitarity and Sharp Hard-Gap Continuous & Discrete Gonek–Hejhal Negative Moments — Paper Theorem 1.8):**
For the Carneiro–Chandee shifted prime-sum weight `w_λ(u)` on `u ∈ (0, 1]`:
(i) For every `λ > 0`, the right-hand difference-quotient limit
`lim_{u → 0⁺} (w_λ(u) - 1) / u = log(e^{-λ} / (1 - e^{-λ})²)` (equivalently, the right derivative
at `0` of the continuous extension setting `w_λ(0) = 1`) vanishes at `λ_unit = 2 log φ`,
the unconstrained minimizer `log((1 + δ_gap)/(1 - δ_gap))` crosses `2 log φ` iff `δ_gap = 1 / √5`,
`C₂(2 log φ; δ_gap) = (log φ) / δ_gap`, and global weight-unitarity `e^{A u} w_{A + 2 log φ}(u) ≤ 1`
holds for all `A ≥ 0` and `u ∈ (0, 1]`.
(ii) Under `RiemannHypothesis` and uniform `δ_gap ∈ (0, 1/2]` simple-zero Hard-Gap on
`[T₀ / 2, 3 * T₀]`, for every fixed shift cutoff `c > 0`, `T₀ ≥ exp(exp 2) + 1`, and
`c / log T₀ ≤ α ≤ 1/2`, the continuous shifted negative moments obey the upper bound
`(1 / T₀) ∫_{T₀}^{2 T₀} ‖ζ(1/2 + α + i t)‖^{-2k} dt ≤ C_{k,c,δ_gap} min(log T₀, 1/α)^{k²}` for
all `k > 0` (where `C_{k,c,δ_gap} > 0` may depend on `k`, `c`, and `δ_gap`), and with a constant
`C_unif(c, δ_gap) > 0` (depending on fixed `c > 0` and `δ_gap`) that is uniform across `k ∈ [1, 2]`.
(iii) Under the same hypotheses, for all `k > 0` and `T₀ ≥ T_J > exp(exp 2)`, the discrete negative
moments obey the upper bound `∑_{T₀ < γ ≤ 2 T₀} ‖ζ'(ρ)‖^{-2k} ≤ C_{k,δ_gap} T₀ (log T₀)^{(k - 1)²}`
at the conjectured Gonek–Hejhal exponent (where `C_{k,δ_gap} > 0` may depend on `k` and `δ_gap`). -/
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
  sorry

/-- **Theorem 2 (Geometry-Free Subharmonic-Disk Adversarial-Boundary Inequality & Uniform Sub-Polynomial Cap — Paper Theorem 1.9):**
For every `δ_gap ∈ (0, 1/2]`, under `RiemannHypothesis` and `δ_gap`-Hard-Gap on `[T₀ / 2, 3 * T₀]`:
(i) Every `Δ_M`-separated finite set `B` in the quarter-gap safe set `E_gap(δ_gap, T₀) ⊆ [T₀, 2 T₀]`
satisfies `(1 / T₀) ∑_{t ∈ B} ‖ζ(1/2 + α + i t)‖^{-2} ≤ C_disk max(1 / α², 2 / (α Δ_M))` for all
`α ∈ [1 / log T₀, 1/2]`.
(ii) For every `ε > 0`, the integrated boundary energy
`∫_{1 / log T₀}^{1/2} ((1 / T₀) ∑_{t ∈ B} ‖ζ(1/2 + α + i t)‖^{-2})^{1/2} dα` is strictly below `ε`
uniformly over all `(M / log T₀)`-separated finite sets `B ⊆ E_gap(δ_gap, T₀)` with
`M ≥ (log T₀) exp(4 √(log₂ T₀ log₃ T₀))` and `T₀ ≥ T_ε`. -/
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
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))) < ε) := by
  sorry

/-- **Theorem 3 (RH-Only Logarithmic Two-Point Chowla Cancellation & Zero-Exceptional-Set Möbius Shell Energy Floor — Paper Theorem 1.10):**
Assuming `RiemannHypothesis`:
(i) For every fixed integer shift `r ≥ 1` and `ε > 0`, the logarithmic two-point Möbius correlation
`(1 / log ω) ∑_{X / ω < n ≤ X} μ(n) μ(n + r) / n` has absolute value at most `ε` for all
sufficiently large `ω` and `X ≥ X₀(ω)` (a self-contained RH-conditional Lean formalization of
Tao 2016, Corollary 1.5).
(ii) For every fixed `c₀ ≥ 1`, there exists `ω₀ = ω₀(c₀) ≥ 4` such that for all `ω ≥ ω₀`,
there exists `X₀ = X₀(c₀, ω) ≥ 16` such that for all `X ≥ X₀`, the Haar-averaged Fejér-smoothed
dyadic Möbius shell energy over `T₀ ∈ [X / ω, X]` is at least `1 / 9`, and consequently every
such sufficiently large logarithmic window `[X / ω, X]` contains a scale `T₀` with smooth shell
energy at least `1 / 10` and unweighted shell energy at least `1 / 20`. -/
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
  sorry

/-- **Theorem 4 (RH-Only Explicit Sub-Horizon `L¹([0, 1])` Dyadic Pair-Correlation Discrepancy Ceiling — Paper Theorem 1.5(1)):**
There exists a threshold `T_RS2 > exp(exp 1)` (the compared declaration verifies existence of
such a threshold without exporting an explicit numeric value) such that, assuming `RiemannHypothesis`,
for every `T₀ ≥ T_RS2`, the dyadic pair-correlation density minus its archimedean spike
`F_{Y,dyad}(T₀, α) = (2π / (T₀ log X)) ∑_{T₀ < γ₁, γ₂ ≤ 2 T₀} m₁ m₂ cos((γ₁ - γ₂) log(X^α)) · 4 / (4 + (γ₁ - γ₂)²) - X^{-2α} log X`
(with `X = T₀ / π`) obeys `∫₀¹ |F_{Y,dyad}(T₀, α) - α| dα ≤ 16.5 / log T₀`. -/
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
  sorry

end HardGapBarrier1.Headline
