-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers where

-- Reusable reflection infrastructure, not tactics. Adapted from
-- https://github.com/the1lab/1lab/tree/a160bd93c20119d47214f4bea2817c58f84e71da/src
-- (1Lab.Reflection and Data.Reflection). See Reflection.HelpersTests
-- for examples. The underlying types are Agda.Builtin.Reflection's.
--
-- Term and Argument are re-exported by TC. Use Subst._∷_ explicitly
-- to distinguish substitution extension from list cons.
open import Reflection.Helpers.TC public
open import Reflection.Helpers.Equality public
open import Reflection.Helpers.Subst public hiding (_∷_)
open import Reflection.Helpers.Signature public
open import Reflection.Helpers.Copattern public
open import Reflection.Helpers.List public
open import Reflection.Helpers.Marker public
open import Reflection.Helpers.Variables public
-- END VIBE
