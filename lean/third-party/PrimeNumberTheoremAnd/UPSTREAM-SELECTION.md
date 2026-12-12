# PrimeNumberTheoremAnd source selection

Source by Alex Kontorovich and the PrimeNumberTheoremAnd contributors, distributed under the [Apache License 2.0](LICENSE). The upstream Wiener module also credits Michael Stoll's EulerProducts proof. Upstream [v4.35.0](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea) resolves to commit `127b50e33f6033e2147921167a117af96d9ba4ea`. Its toolchain is Lean 4.35.0 and its mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`.

[Provenance](PROVENANCE.md) lists all file renamings and syntax changes. SmoothExistence and Wiener omit the Architect import and blueprint annotations. Wiener retains upstream lines 1–312 and 388–2464 before removing those annotations. The omitted block contains two unused unproved Fourier bounds, a definition of absolute continuity and a corollary. The retained proof uses the separate W21 estimates. The remaining material after WeakPNT is unnecessary here. No LeanArchitect, PrimeCert, LeanCert or checkdecls installation is needed.

## Original files

SHA-256 hashes refer to the original bytes before the changes described above.

| Upstream file | SHA-256 |
| --- | --- |
| [LICENSE](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/LICENSE) | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| [PrimeNumberTheoremAnd/Fourier.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/Fourier.lean) | `44d2c28b251be0296f897e43a75a055f346a6199849b54ab204240fe4099e6c2` |
| [PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean) | `e688bf925c2130b291c536d3b93b72c20e41ae95d530c90915921d75a6f52504` |
| [PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean) | `c1cdb6bb509c6178bf17868c57e5b53721b87fb2774ef8562bc5945ffe5b11ae` |
| [PrimeNumberTheoremAnd/SmoothExistence.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/SmoothExistence.lean) | `e689045a2d7f92c71c68fda6aa69a89d4a8692187475ba432ed010f453110ea0` |
| [PrimeNumberTheoremAnd/Sobolev.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/Sobolev.lean) | `fe06e13fad5b47dbd324307ba246110515c4cb50f4c41d6cb15764fd53b1b8ef` |
| [PrimeNumberTheoremAnd/Wiener.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/Wiener.lean) | `7bd40c9cffedc1d9a0f675ea971c6719e490b1b106807459d549145f30d70f05` |
