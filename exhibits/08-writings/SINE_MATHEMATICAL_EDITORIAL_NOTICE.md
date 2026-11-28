# Mathematical editorial notice — *The Sine in the Costume*

**28 November 2026 · public-edition erratum / source-bound literary record**

This literary work is a historical narrative of discovery, revision and fallible
verification. It is not a peer-reviewed mathematical theorem. The assertions
identified below **must not be cited as proved results**.

The narrative defines a real symmetric matrix $A_N(a)$ whose entries are
$a^{|i-j|}$ off the diagonal and zero on the diagonal:
$A_N(a)=T_N(a)-I$, where $T_N(a)$ is the AR(1) correlation matrix.

In Hunt V and again in its apparently corrected conclusion, the narrative
identifies

$$
\kappa_2(A_N(a)) \longrightarrow \frac{1+a}{1-a}.
$$

**That assertion is false for the conventional spectral 2-norm condition
number** of (A_N(a)). For a real symmetric invertible matrix the condition
number is (max_i|lambda_i|/min_i|lambda_i|); it is governed by the
eigenvalue closest to **zero in absolute value**, not the magnitude of the
most negative eigenvalue. The stated expression is a ratio of opposite
signed spectral edge magnitudes, **not** (kappa_2(A_N(a))).

The previous mathematical editorial review reported
(kappa_2(A_{40}(0.42))approx168.3310931), compared with the
incorrect claimed value ($\frac{1+0.42}{1-0.42}$approx2.4482759).
The source also has a singular example at $a=1/2, N=10$.
These are counterexamples to the published conditioning interpretation.

The stronger assertions that **all** record near-singularity locations
are continued-fraction convergent denominators and that the golden ratio
is the **universal** worst-conditioning parameter have *not* been
established for a defined metric and domain. They require independent
mathematical correction.

Likewise, the Chebyshev determinant identity, secular equation,
rational/irrational singularity criterion and inertia staircase in this
literary account should not be cited as source-checked theorems merely
on the strength of this publication. They require their own proof/source
review.

The historical narrative remains readable; this prominent notice
overrides its mistaken conditioning and universal assertions. The
original is preserved in a separate private source archive, and the
public edition is not represented as a fresh Lean proof or completed
mathematical referee.
