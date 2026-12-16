import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset

/-!
# Weights on the representations ℓ = c u

The dyadic block of the maximal estimate uses H = 2 C, with c ≤ H.
The overlap inequality applies to any subset of the divisors up to H.
No asymptotic bound for divisors or heights is used here.
-/

namespace PrescribedOrder

/-- Count divisors whose size is bounded by H. -/
def shortCount (H u : ℕ) : ℕ := #{d ∈ u.divisors | d ≤ H}

/-- Fix a representation c*u. Every alternative first factor k ≤ H divides c*u,
and can thus be written as a product e*d with e ∣ c and d ∣ u, d ≤ H. -/
theorem representation_bound {H c u : ℕ} (hc : 0 < c) (hu : 0 < u)
    (S : Finset ℕ) (hs : ∀ k ∈ S, k ∣ c*u ∧ k ≤ H) :
    S.card ≤ c.divisors.card * shortCount H u := by
  let T := u.divisors.filter (fun d => d ≤ H)
  have hsub : S ⊆ (c.divisors ×ˢ T).image (fun w => w.1 * w.2) := by
    intro k hk
    obtain ⟨hd, hkH⟩ := hs k hk
    obtain ⟨e, d, he, hd', hed⟩ := Nat.dvd_mul.mp hd
    have hdk : d ∣ k := hed ▸ Nat.dvd_mul_left d e
    have hdH : d ≤ H := (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd
      (Nat.mul_pos hc hu)) hdk).trans hkH
    refine mem_image.mpr ⟨(e,d), mem_product.mpr ⟨?_, ?_⟩, hed⟩
    · exact Nat.mem_divisors.mpr ⟨he, hc.ne'⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd', hu.ne'⟩, hdH⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_product _ _))

/-- The exact finite inequality before estimates on τ, φ and the divisor weight. -/
theorem overlap {ℓ H : ℕ} (hℓ : 0 < ℓ) (S : Finset ℕ)
    (hs : ∀ c ∈ S, c ∣ ℓ ∧ c ≤ H) :
    (∑ c ∈ S, ((c.totient * (ℓ/c).totient : ℕ) : ℝ) /
      ((ℓ.totient * (c.divisors.card * shortCount H (ℓ/c)) : ℕ) : ℝ)) ≤ 1 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hcard := card_pos.mpr hne
  have hreal : (0 : ℝ) < S.card := Nat.cast_pos.mpr hcard
  refine (sum_le_card_nsmul S _ (1 / (S.card : ℝ)) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul, mul_one_div_cancel hreal.ne']
  intro c hc
  have hdiv := (hs c hc).1
  have hc0 := Nat.pos_of_dvd_of_pos hdiv hℓ
  have hu0 := Nat.div_pos (Nat.le_of_dvd hℓ hdiv) hc0
  have hrep := representation_bound (H := H) hc0 hu0 S (by
    rw [Nat.mul_div_cancel' hdiv]
    exact hs)
  have hden := Nat.mul_pos (Nat.totient_pos.mpr hℓ) (hcard.trans_le hrep)
  have hphi := Nat.totient_super_multiplicative c (ℓ/c)
  rw [Nat.mul_div_cancel' hdiv] at hphi
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden) hreal, one_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul hphi hrep)

end PrescribedOrder

#print axioms PrescribedOrder.representation_bound
#print axioms PrescribedOrder.overlap
