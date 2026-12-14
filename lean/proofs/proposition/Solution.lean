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

/- A termwise equality must be lifted to an equality of sequences under Summable. -/
private theorem szablowski244C_claim_of_target (h : wishpool_target_prop) : claim := by
  intro a b c d q t hqLower hqUpper ht hdenom
  have htargetDenom : ∀ n i : ℕ, i ≤ n → szablowskiConnectionDenom a b c d q n i ≠ 0 := by
    intro n i hi
    rw [szablowski244C_connectionDenom_eq]
    exact hdenom n i hi
  obtain ⟨p, hrec, hiter⟩ := h a b c d q t hqLower hqUpper ht htargetDenom
  refine ⟨p, ?_, ?_⟩
  · simpa only [szablowskiThreeTermRecurrence, ThreeTermRecurrence] using hrec
  · intro n x hx hdefined
    have htargetDefined : szablowskiSeriesDefinedThrough a b c d q x t n := by
      intro j hj
      have hterms :
          szablowskiSeriesTerm a b c d q x (q ^ j * t) =
            seriesTerm a b c d q x (q ^ j * t) :=
        funext (szablowski244C_seriesTerm_eq a b c d q x (q ^ j * t))
      change Summable (szablowskiSeriesTerm a b c d q x (q ^ j * t))
      rw [hterms]
      exact hdefined j hj
    have heq := hiter n x hx htargetDefined
    rw [szablowski244C_jacksonIterate_eq, szablowski244C_generating_eq] at heq
    exact heq

/-- The first Jackson derivative already has no polynomial multiplier at admissible parameters. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact D5.S3.Analysis.SzablowskiProblem1Refutation.result
    (szablowski244C_claim_of_target h)
