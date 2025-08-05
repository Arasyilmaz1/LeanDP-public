import SampCert
import Mathlib.Probability.ProbabilityMassFunction.Basic
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Definitions
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.BasicLemmas

open SLang
open PMF
open RandomizedResponse
open ENNRealLemmas

-- UNDER CONSTRUCTION --

def coeff_1 (num : Nat) (den : PNat) : NNRat := den / (2 * num)
def coeff_2 (num : Nat) (den : PNat) : NNRat := den / (4 * num) - 1/2

/- Given a list of booleans, p_pushforward returns the proportion of "yes" responses
-/
def p_pushforward (l : List Bool) : NNRat :=
  let true_count := (l.filter (fun b => b)).length
  (true_count) / l.length

/- Given a list of users and a query, p_actual returns the proportion of "yes" responses
   Our goal is to estimate p_actual. This is p in Kaumath. -/
def p_actual {T : Type} (query: T -> Bool) (l : List T) : NNRat :=
  let bool_lst := l.map query
  p_pushforward bool_lst

/- Unbiased estimator. This is p_tilda in Kaumath. -/
def p_estimate {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) : SLang NNRat := do
  let randomized ← RRSample query num den h l
  let avg_yes := p_pushforward randomized -- this is like 1/n ∑ Y_i in the paper
  /- now "return avg_yes" would gives a function that, for each NNRat q,
     returns the probability that the proportion of "yes" responses
     after doing randomized response on l is equal to q. What we return is just
     this but recentered and rescaled appropriately. -/
  return (coeff_1 num den) * avg_yes - (coeff_2 num den)

/- Not sure if we need this, this just rewrites the RR definition -/
lemma RRSample_diff_lengths_simp {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  RRSample query num den h l a = (if l.length = a.length then RRSample query num den h l a else 0) := by
  split
  next h_1 => simp
  next h_1 =>
    rw [RRSample_diff_lengths]
    simp
    exact h_1

lemma RRSample_diff_lengths_simp_q {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) (k : NNRat):
  RRSample query num den h l a * (k : NNReal) = (if l.length = a.length then RRSample query num den h l a * (k : NNReal) else 0) := by
  sorry

lemma empty_iff_len_zero_ite {T : Type} [DecidableEq T] (l : List T):
  (if 0 = l.length then a else b) = (if l = [] then a else b) := by
  rw [@eq_ite_iff]
  cases l with
  | nil => simp
  | cons _ _ => simp [List.length, Nat.succ_ne_zero]

lemma estimator_unbiased_helper {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
 (∑' (b : List Bool),
    if l.length = b.length then RRSample query num den h l b * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 num den))
    else 0) =
  (p_actual query l : NNReal) := by
   induction l with
  | nil =>
    simp
    conv =>
      enter [1, 1, b]
      rw [empty_iff_len_zero_ite]
    simp_all only [tsum_ite_eq]
    simp [RRSample, -mapM]
    simp [p_pushforward, p_actual]
  | cons hd tl ih =>
    
    sorry

/-Expected value formula. Is this what we want? -/
lemma estimator_unbiased {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  ∑' (q : NNRat), (p_estimate query num den h l q) * (q : NNReal) = (p_actual query l : NNReal) := by
  simp [p_estimate]
  have h1 (q : NNRat): (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 num den) then RRSample query num den h l a else 0) * (q : NNReal) =
    (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 num den) then RRSample query num den h l a * (q : NNReal) else 0) := by
      rw [← ENNReal.tsum_mul_right]
      aesop
  conv =>
    enter [1, 1, q]
    rw [h1]
  rw [@ENNReal.tsum_comm]
  simp_all [ite_not]
  conv =>
    enter [1, 1, b]
    rw [RRSample_diff_lengths_simp_q]
  rw [←estimator_unbiased_helper query num den h l]
