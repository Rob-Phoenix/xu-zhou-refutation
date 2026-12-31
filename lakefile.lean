import Lake
open System Lake DSL

/-!
XuZhouRefutation — Lean project for the Xu–Zhou refutation track.

The three `require` lines below are copied verbatim from the lakefile of
the host project `openai/math` at commit
3344da59991ed94f9ba711217b29c1d760badfa6 (the team's reproduction record:
`track-b-work/reproduction-pin-2026-12-25.md`), whose lake-manifest
resolves exactly this stack. As in that lakefile, the shared dependency
(mathlib) is declared last: Lake resolves later requirements first, so
these pins override the older versions in the upstream packages' own
manifests (notably cslib's own lakefile, which names a different mathlib
revision — the host resolution at d13f23b… is the one the team's builds
have verified).

Toolchain: leanprover/lean4:v4.34.1 (see lean-toolchain), the toolchain
of the host project and of the Mathlib pin.
-/

package XuZhouRefutation where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require complexitylib from git
  "https://github.com/cslib-community/complexitylib.git" @ "242879e6913ca3b29005f7c48536896983d2ad2f"

require cslib from git
  "https://github.com/leanprover/cslib" @ "254e30e6d4299c51323aaeaf5f51a4763b375d4a"

-- Declare shared dependencies last: Lake resolves later requirements first.
-- These pins override the older versions in the upstream packages' manifests.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib XuZhouRefutation where
  roots := #[`XuZhouDefs, `Substrate, `Williams, `Target]
