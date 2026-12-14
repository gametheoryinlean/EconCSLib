---
id: foundation.utility.positive_affine_uniqueness
title: Positive Affine Uniqueness Of Utility
kind: theorem
status: staged
uses:
  - foundation.utility.expected_utility_representation
lean:
  modules:
    - EconCSLib.Foundation.Utility.AffineTransform
  declarations:
    - IsPositiveAffineOf
    - IsPositiveAffineOf.preserves_le
    - IsPositiveAffineOf.preserves_representation
    - IsPositiveAffineOf.symm
    - IsPositiveAffineOf.isLinearUtility
    - IsPositiveAffineOf.expectedValue
    - IsLinearUtility.isPositiveAffineOf
    - IsLinearUtility.isPositiveAffineOf_iff
    - IsLinearUtility.isPositiveAffineOf_of_representsPreference
    - IsLinearUtility.representsPreference_iff_isPositiveAffineOf
    - expectedValue_isPositiveAffineOf_iff
    - expectedValue_representsPreference_iff_isPositiveAffineOf
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
tags:
  - utility
  - affine
  - vnm
---

# Positive Affine Uniqueness Of Utility

If two expected-utility functions represent the same preference over lotteries,
then they differ by a positive affine transformation:
$$
  v(L)=a u(L)+b
  \quad\text{with}\quad a>0.
$$

Conversely, a positive affine transformation of a representing utility function
represents the same preference relation.

## Proof Sketch

The order-preserving direction is immediate from $a>0$. For uniqueness, if $u$
is constant over all lotteries then $v$ is also constant and differs by an
additive shift ($a=1$). Otherwise choose two lotteries $L_{\min}, L_{\max}$
with $u(L_{\min}) < u(L_{\max})$ (hence $v(L_{\min}) < v(L_{\max})$) and set
$a = (v(L_{\max}) - v(L_{\min})) / (u(L_{\max}) - u(L_{\min})) > 0$ and
$b = v(L_{\min}) - a\,u(L_{\min})$. For any lottery $L$, taking an appropriate
convex mixture `Lottery.mix` of $L, L_{\min}, L_{\max}$ yields an indifference
between two lotteries under $u$, hence under $v$, and linearity of $u$ and $v$
forces $v(L) = a\,u(L) + b$. Evaluating on degenerate lotteries `Lottery.pure`
specializes the equivalence directly to outcome payoff functions.

All directions (linear-utility uniqueness, preference-representation
biconditionals, and outcome-level expected-utility uniqueness) are formally
verified in `EconCSLib/Foundation/Utility/AffineTransform.lean`.

## References

- [MSZ, Chapter 2, Thm. 2.22] Maschler, Solan, and Zamir, *Game Theory*. Uniqueness of expected utility up to positive affine transformation.
- [MSZ, Chapter 2, Exercise 2.19] Maschler, Solan, and Zamir, *Game Theory*. Inverse of a positive affine transformation.
