/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

open Strata

/-!
# Nat Counterexample Battery

Tests the verifier's response to false nat properties.

A false claim is never reported as proved. Whether it comes back as `❌ fail` or `❓ unknown`
depends on the solver: Core reports a model of a query that leaves recursive definitions out as
`❓ unknown` unless its second query, with the definitions and a short time limit, confirms it.
Each claim is stated twice, as a `check` in the body and as an `ensures`; a `check` is not
assumed by what follows, so the two are reported independently.
-/

/-- The obligations `unproved` are not proved, and every other one is. The solver's answer to a
false claim over `nat` is `fail` or `unknown`, depending on how far its second query gets. -/
private def expectUnproved (p : StrataDDM.Program) (unproved : List String) : IO Unit := do
  let rs ← Strata.Boole.verify "cvc5" p (options := .quiet)
  for l in unproved do
    unless rs.any fun r => r.obligation.label == l && !r.isSuccess do
      throw (IO.userError s!"{l} unexpectedly verified")
  for r in rs do
    if !unproved.contains r.obligation.label && !r.isSuccess then
      throw (IO.userError s!"{r.obligation.label} did not verify")

-- ── Test 1: simple false claim ─────────────────────────────────────────────
-- nat_toInt(a) < nat_toInt(b) does not hold in general.
-- With the current solver encoding, cvc5 returns `unknown` (no candidate model).

private def nat_false_lt_prog : StrataDDM.Program :=
#strata
program Boole;

procedure test_false_lt (a : nat, b : nat) returns ()
spec { ensures [claim_post]: nat_toInt(a) < nat_toInt(b); }
{ check [claim]: nat_toInt(a) < nat_toInt(b); };

#end

#eval expectUnproved nat_false_lt_prog ["claim", "claim_post"]

-- ── Test 2: constrained sum — unique counterexample ───────────────────────
-- Given nat_toInt(a) = 73 and nat_toInt(a + b) = 200, it must be that
-- nat_toInt(b) = 127.  The verifier cannot prove nat_toInt(b) = 0.
--
-- NOTE: cvc5 returns `unknown` with a partial candidate (e.g. a=2, b=4) that
-- violates the requires.  The candidate validator rejects it, and the re-query
-- also times out.  The result is ❓ unknown — a conservative sound response.
-- (With a longer timeout or a fine-tuned solver config the result becomes ❌ fail.)

private def nat_sum_prog : StrataDDM.Program :=
#strata
program Boole;

procedure test_sum_counterexample (a : nat, b : nat) returns ()
spec {
  requires nat_toInt(a) == 73;
  requires nat_toInt(nat_add(a, b)) == 200;
  ensures [claim_post]: nat_toInt(b) == 0;
}
{ check [claim]: nat_toInt(b) == 0; };

#end

#eval expectUnproved nat_sum_prog ["claim", "claim_post"]
