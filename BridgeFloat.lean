/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Bridge from `Float` to the reals

Relates Lean core's logical model of `Float` and `Float32` (`Float.Model`, `Float32.Model`) to
Mathlib's real numbers: the real value of a finite float, and the rounding error of each
arithmetic operation.
-/
