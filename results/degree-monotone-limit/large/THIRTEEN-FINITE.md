# A finite inequality from order thirteen on

Use the notation of [the order-thirteen proof](THIRTEEN.md). For every graph saturated with respect to degree-monotone paths of order \(k\ge13\), with \(n\ge60\) vertices and \(e\) edges, we have
\[
                          260e\ge379n .
\]
Thus for \(n\ge60\), \(h(n,k)\ge\lceil379n/260\rceil\). No optimality of the cutoff is asserted.

Let \(P\) count the peaks of degree at least four. At maximum degree at most three or \(P\le2\), use \(2e\ge3n-5\) from [the earlier finite arguments](ELEVEN-FINITE.md), giving
\[
                    260e-379n\ge11n-650>0 .
\]
For \(P\ge3\) at maximum degree four, the [stronger degree-four bound](TWELVE-FINITE.md) gives \(79e\ge116n\), with \(116/79>379/260\).

It remains to consider \(P\ge3\) and maximum degree at least five. All lows and all cubics with a unique higher neighbor are ready as in [the finite lower bound](TEN-FINITE.md), since each misses a higher peak. Likewise all degree-four peaks are ready. The avoidance and rotation tests in the order-thirteen proof apply unchanged. For example, when a higher neighbor of a cubic is to be reached by a prefix avoiding a given peak, the insertion that supplies this prefix is available as in [the order-twelve argument](TWELVE-FINITE.md).

There are two further places where readiness might matter. A transfer of 460 to a four with a single higher neighbor and three lower slots requires a direct charge above 121.5. A deficit at a five with just one neighbor of at least its own degree also needs such a direct charge. For the latter the other lower bills, including those through a \(T\), are at most 271 each if there is no large direct charge. The special transfer to a four is excluded at this five by the argument just below.

In either case consider a directly charged low, whose other neighbor belongs to a \(Z,Y\) or \(T\). For the four, its higher neighbor cannot be a peak. For the five, a sole **equal** neighbor cannot be a peak. Indeed insertion from the low to that peak would make the peak terminal. It could not be used before the raised low. At most four vertices are possible up to and including the raised low, then at most the payer and the terminal peak. A new path must use the raised low, as merely raising the peak allows no new continuation. This contradicts \(k\ge13\).

The special four therefore misses a higher peak and is ready. Its higher neighbor is a five with a higher neighbor of its own and \(g\ge q-1\). The latter forces all higher successors to be terminal, so the five needs an equal neighbor as well to give \(s\ge q-4\) there. This excludes a special transfer at any five with only one high neighbor. The five receiving a deficit across an equal edge also has a higher successor, as required. These are the additional conclusions needed for the allocation, whose sum proves the result.
