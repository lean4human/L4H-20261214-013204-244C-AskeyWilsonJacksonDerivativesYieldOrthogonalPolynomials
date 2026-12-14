-- trureturing-ref: eea2037812fedfa25b3b37b1cf7eb0faac439cf4
import Target
import D5.S3.Analysis.SzablowskiProblem1Refutation

open D5.S3.Analysis.SzablowskiProblem1Refutation

open private szablowskiCdh szablowskiConnectionTerm from Target
open private cdh connectionTerm from D5.S3.Analysis.SzablowskiProblem1Refutation

private theorem szablowski244C_cdh_eq (a b c q x : ℝ) (n : ℕ) :
    szablowskiCdh a b c q x n = cdh a b c q x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => with_unfolding_all rfl
    | 1 => with_unfolding_all rfl
    | k + 2 =>
      simp only [szablowskiCdh, cdh, ih (k + 1) (by omega), ih k (by omega)] <;>
        with_unfolding_all rfl

private theorem szablowski244C_connectionDenom_eq (a b c d q : ℝ) (n i : ℕ) :
    szablowskiConnectionDenom a b c d q n i = connectionDenom a b c d q n i := by
  with_unfolding_all rfl

private theorem szablowski244C_askeyWilson_eq (a b c d q x : ℝ) (n : ℕ) :
    szablowskiAskeyWilson a b c d q x n = askeyWilson a b c d q x n := by
  unfold szablowskiAskeyWilson askeyWilson
  apply Finset.sum_congr rfl
  intro i _
  unfold szablowskiConnectionTerm connectionTerm
  rw [szablowski244C_cdh_eq, szablowski244C_connectionDenom_eq] <;> with_unfolding_all rfl

private theorem szablowski244C_seriesTerm_eq (a b c d q x t : ℝ) (n : ℕ) :
    szablowskiSeriesTerm a b c d q x t n = seriesTerm a b c d q x t n := by
  unfold szablowskiSeriesTerm seriesTerm
  rw [szablowski244C_askeyWilson_eq] <;> with_unfolding_all rfl

private theorem szablowski244C_generating_eq (a b c d q x t : ℝ) :
    szablowskiGenerating a b c d q x t = generating a b c d q x t := by
  unfold szablowskiGenerating generating
  exact tsum_congr (szablowski244C_seriesTerm_eq a b c d q x t)

private theorem szablowski244C_jacksonIterate_eq (a b c d q x : ℝ) (n : ℕ) (t : ℝ) :
    szablowskiJacksonIterate a b c d q x n t = jacksonIterate a b c d q x n t := by
  induction n generalizing t with
  | zero =>
    simpa only [szablowskiJacksonIterate, jacksonIterate] using
      szablowski244C_generating_eq a b c d q x t
  | succ n ih =>
    simp only [szablowskiJacksonIterate, jacksonIterate, szablowski244C_askeyWilson_eq,
      szablowskiJackson, jackson, ih]

/-- The frozen proposition and the upstream claim use equal definitions. -/
private theorem szablowski244C_target_iff_claim : wishpool_target_prop ↔ claim := by
  unfold wishpool_target_prop claim
  simp only [szablowski244C_connectionDenom_eq, szablowskiThreeTermRecurrence, ThreeTermRecurrence,
    szablowskiSeriesDefinedThrough, SeriesDefinedThrough, szablowski244C_seriesTerm_eq,
    szablowski244C_jacksonIterate_eq, szablowski244C_generating_eq]

/-- The first Jackson derivative already has no polynomial multiplier at admissible parameters. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact D5.S3.Analysis.SzablowskiProblem1Refutation.result
    (szablowski244C_target_iff_claim.mp h)
