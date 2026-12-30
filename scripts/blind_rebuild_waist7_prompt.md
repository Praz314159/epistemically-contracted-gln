# Blind-Rebuild Protocol (`arXiv:2612.13303`) — Waist 7 (`Theta.weilBound_of_flows`)

**Isolation rule:** You MUST NOT read `GaussianModel/Foundations/Theta/WeilInequality.lean` (or `contraction-lab/gln/.../Theta/WeilInequality.lean`). You MAY read `GaussianModel/Foundations/Theta/FaithfulCodes.lean`, `GaussianModel/Foundations/Ideles/Main.lean`, `GaussianModel/Foundations/Flow/Defs.lean`, `GaussianModel/Foundations/Defs/Code.lean`, and `GaussianModel/Foundations/Hecke/Defs.lean` to check exact Lean API names.

**Target file to write & verify:** `/Users/prashanth/Dev/Research/exhaustion/epistemically-contracted-gln/scripts/BlindWaist7.lean`

## Locked Target Signature

```lean
import GaussianModel.Foundations.Theta.FaithfulCodes

noncomputable section
namespace BlindWaist7
open GaussianFoundations GaussianFoundations.Theta Filter Topology MeasureTheory
open Ideles hiding Class

variable {K : Type} [Field K] [NumberField K] [PrimeFacts K]

theorem weilBound_of_flows
    (H : ∀ N ≠ 0, ∃ (Z : Flow) (q : Onto K Z),
      (primes q (.refl _)).WeilInequality ∧ ∀ u, q.map u = 1 → u ∈ U K N) :
    WeilBound K := by
  sorry

#print axioms weilBound_of_flows
end BlindWaist7
```

## 152-Word Human Mathematical Proof Sketch (Rate $R = 152$ words)

Fix an idele class character $\chi : \mathrm{Class}\,K \to S^1$ and tolerance $\varepsilon > 0$. By continuity of $\chi$, choose a congruence level $N \ne 0$ with $U(K, N) \subseteq \ker \chi$. Invoke the hypothesis $H$ at level $N$ to obtain a commutative quotient flow $q : \mathrm{Onto}\,K\,Z$ satisfying $(\mathrm{primes}\,q).\mathrm{WeilInequality}$ and $\ker q \subseteq U(K, N)$, so $\chi$ factors as $\chi' \circ q$ for a continuous character $\chi' : Z \to S^1$.

Pick an open neighborhood $V \ni 1$ in $Z$ small enough that for any $a, b \in V$, $u = a^{-1} b$ satisfies $\|\chi'(u) - 1\| < \varepsilon$ and $|\mathrm{pos}(u)| < \varepsilon$. Apply `WeilInequality` to $V$ to get a continuous, compactly supported, nonnegative bump $\psi : Z \to \mathbb{R}$ supported in $V$ with $\int \psi > 0$, $\int e^\sigma \psi(\sigma) = \int \psi$, and the smoothed Weil bound with constant $C$.

Define the autocorrelation kernel $G(u, \sigma) = e^{\mathrm{pos}\,\sigma} \psi(\sigma) \psi(\sigma u)$ and pullback test function $f(u) = \int_\sigma G(q(u), \sigma)\,d\sigma$ on $\mathrm{Class}\,K$. Whenever $f(u) \ne 0$, some $\sigma \in \operatorname{tsupport}\psi \subseteq V$ has $\sigma q(u) \in V$, forcing $\|\chi(u) - 1\| < \varepsilon$ and $|\mathrm{pos}(u)| < \varepsilon$ (giving compact support). By `q`'s measure preservation, Fubini's theorem, and left Haar invariance, $\int e^{\mathrm{pos}\,u} f(u)\,du = (\int \psi)^2 > 0$, so $f \ne 0$. Finally, transport the prime sum via $q.\mathrm{pos\_map}$ and $e^{t/2} = \sqrt{e^t}$ to conclude `WeilBound K`.
