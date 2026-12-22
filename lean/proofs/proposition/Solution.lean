import Target
import Mathlib

theorem cutFactors_iff_noMinor {n : ℕ} {d : Fin n → ℕ}
    (ψ : PartyBasis d → ℂ) (s : Finset (Fin n)) :
    factorsAcross ψ s ↔ ¬ nonzeroCutMinor ψ s := by
  classical
  constructor
  · rintro ⟨a, b, h⟩ ⟨x₁, x₂, y₁, y₂, minor⟩
    apply minor
    rw [h, h, h, h]
    ring
  · intro noMinor
    by_cases vanishes : ∀ x : LeftBasis d s, ∀ y : RightBasis d s,
        ψ (mergedBasis x y) = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun x y => by simp [vanishes x y]⟩
    · push Not at vanishes
      obtain ⟨x₀, y₀, pivot⟩ := vanishes
      refine ⟨fun x => ψ (mergedBasis x y₀),
        fun y => ψ (mergedBasis x₀ y) / ψ (mergedBasis x₀ y₀), ?_⟩
      intro x y
      rw [← mul_div_assoc, eq_div_iff pivot]
      by_contra distinct
      exact noMinor ⟨x, x₀, y, y₀, distinct⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n d ψ _ _ _
  constructor
  · intro genuine s nonempty proper
    by_contra noMinor
    exact genuine s nonempty proper ((cutFactors_iff_noMinor ψ s).mpr noMinor)
  · intro hasMinor s nonempty proper factor
    exact (cutFactors_iff_noMinor ψ s).mp factor (hasMinor s nonempty proper)
