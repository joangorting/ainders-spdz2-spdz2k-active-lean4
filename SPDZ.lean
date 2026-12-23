/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import SPDZ.Defs
public import SPDZ.FinProb
public import SPDZ.AuthShare
public import SPDZ.FieldMAC
public import SPDZ.FieldProtocol
public import SPDZ.SelectiveFailure
public import SPDZ.FieldTightness
public import SPDZ.RingMAC
public import SPDZ.RingProtocol
public import SPDZ.Main

/-!
# Track DK14: Aarhus SPDZ2 and SPDℤ2k active security

Re-exports every module of the development:

* `SPDZ.Defs` — public definitions (uniform finite probability, circuits, authenticated
  shares, the SPDZ2 / single-batch / SPDℤ2k protocols and their simulators);
* `SPDZ.FinProb`, `SPDZ.AuthShare` — probability and share algebra;
* `SPDZ.FieldMAC`, `SPDZ.FieldProtocol`, `SPDZ.FieldTightness` — Pillar 1 (SPDZ2);
* `SPDZ.SelectiveFailure` — Pillar 2 (single-batch separation);
* `SPDZ.RingMAC`, `SPDZ.RingProtocol` — Pillar 3 (SPDℤ2k);
* `SPDZ.Main` — the three flagship theorems.
-/
