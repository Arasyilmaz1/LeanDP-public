import Mathlib.Probability.ProbabilityMassFunction.Basic
import SampCert
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Definitions
import SampCert.DifferentialPrivacy.Pure.Local.Normalization
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Properties.PMFProof
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Properties.BasicLemmas
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Properties.DPProof


def RRSamplePushForward (num : Nat) (den : PNat) (h: 2 * num < den) (l : List Bool) : SLang (List Bool) := do
  l.mapM (fun x => RRSinglePushForward num den h x)

namespace RAPPOR
open RandomizedResponse SLang

/- Definition of One-Time Basic RAPPOR. -/

/- One-hot encoding of a vector-/
def one_hot {T : Type} (n : Nat) (query : T -> Fin n) (v : T) : List Bool := List.ofFn (fun i => query v = i)

/- One-Time Basic RAPPOR for a single user.
   We follow the description in "LDP Protocols for Frequency Estimation"
   by Wang et al.
   The rational privacy parameter lambda = num/den relates to the parameter
   f in the paper via the equation lambda = 1/2 (1 - f).
-/

def RAPPORSingleSample {T : Type} (n : Nat) (query: T -> Fin n) (num : Nat) (den : PNat) (h: 2 * num < den) (v : T) : SLang (List Bool) := do
  RRSamplePushForward num den h (one_hot n query v)

/- One-Time Basic RAPPOR for a dataset of users. -/
def RAPPORSample {T : Type} (n : Nat) (query: T -> Fin n) (num : Nat) (den : PNat) (h: 2 * num < den) (v : List T) : SLang (List (List Bool)) := do
  v.mapM (fun x => RAPPORSingleSample n query num den h x)

end RAPPOR

/- Next, we show that the One-Time Basic RAPPOR algorithm
   is ε-differentially private with ε = 2 ln (1/2 + λ)/(1/2 - λ). -/

/- This allows us to use prob_ind_prob in the RAPPOR DP proof -/
lemma RAPPOR_prob_of_ind_prob_PMF {T : Type} (n : Nat) (query: T -> Fin n) (num : Nat) (den : PNat) (h: 2 * num < den) (v : List T) (a: List (List Bool)) (k : v.length = a.length) :
  RAPPORSample_PMF n query num den h v a = (∏'(i: Fin v.length), RAPPORSingleSample n query num den h (v.get i) (a.get (Fin.cast k i ))):= by apply prod_of_ind_prob

lemma RAPPORSingle_DP {T : Type} (n : Nat) (query: T -> Fin n) (num : Nat) (den : PNat) (h: 2 * num < den) (v u : T) (b : List Bool):
  (RAPPORSingleSample n query num den h v b) / (RAPPORSingleSample n query num den h u b) ≤ ((1/2 + num / den) / (1/2 - num / den))^2 := by sorry

/- This extends the previous DP lemma to a dataset of arbitrary size -/
lemma RAPPORSample_is_DP {T : Type} (n : Nat) (query: T -> Fin n) (num : Nat) (den : PNat) (h: 2 * num < den) (b : List Bool):
  DP_withUpdateNeighbour (RAPPORSample_PMF n query num den h) (2 * Real.log ((2⁻¹ + num/den) / (2⁻¹ - num/den)))
   := by sorry



lemma prod_of_ind_prob (β : Type) [LawfulMonad SLang] [DecidableEq β] (f : T -> SLang β) (a : List β) (l : List T) (k : l.length = a.length) :
  mapM f l a = (∏' (i : Fin l.length), f (l.get i) (a.get (Fin.cast k i))) := by
  induction l generalizing a with
  | nil =>
    simp[-mapM]
    rw[List.length_nil] at k
    symm at k
    apply List.eq_nil_of_length_eq_zero at k
    rw[k]
  | cons hd tl ih =>
    cases a with
    | nil =>
      simp at k
    | cons b c =>
      rw [mapM_dist_cons]
      rw [ih c]
      rw [@tprod_fintype]
      rw [@tprod_fintype]
      simp
      rw[Fin.prod_univ_succ]
      simp at k
      apply Eq.refl
      aesop
