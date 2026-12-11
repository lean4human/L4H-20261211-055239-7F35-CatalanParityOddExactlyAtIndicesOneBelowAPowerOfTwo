-- trureturing-ref: b0f7c01b01511ea00428c1b6edad5dd2b372eaf8
import Target
import D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity

theorem wishpool_solution : wishpool_target_prop := by
  intro m
  have h := D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity.binary_catalan (m + 1)
  simp only [
    D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity.catalanSeries,
    D5.S1.Recurrence.Invariants.CatalanCompositionSquareParity.catalanUnit,
    PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul, PowerSeries.catalanSeries_coeff] at h
  change ((catalan m : ℤ) : ZMod 2) = 1 ↔ ∃ k : ℕ, m + 1 = 2 ^ k at h
  simpa only [Int.cast_natCast, ZMod.natCast_eq_one_iff_odd] using h
