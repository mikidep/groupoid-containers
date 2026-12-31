-- BEGIN VIBE
-- Boolean counterpart of 1Lab's discrete reflected syntax, adapted 2026-12-31.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Equality where

open import Reflection.Helpers.Term
open import Agda.Builtin.Char using (primCharEquality)
open import Agda.Builtin.Float using (primFloatToWord64)
open import Agda.Builtin.String using (primStringEquality)
open import Agda.Builtin.Word using (primWord64ToNat)
open import Cubical.Data.Bool.Base using (_and_)

-- TODO: check vibe
same-info : ArgInfo → ArgInfo → Bool
same-info (arg-info v (modality r q)) (arg-info w (modality s p)) =
  vis v w and rel r s and qty q p where
  -- TODO: check vibe
  vis : Visibility → Visibility → Bool
  vis visible visible = true
  vis hidden hidden = true
  vis instance′ instance′ = true
  vis _ _ = false

  -- TODO: check vibe
  rel : Relevance → Relevance → Bool
  rel relevant relevant = true
  rel irrelevant irrelevant = true
  rel _ _ = false

  -- TODO: check vibe
  qty : Quantity → Quantity → Bool
  qty quantity-0 quantity-0 = true
  qty quantity-ω quantity-ω = true
  qty _ _ = false

-- TODO: check vibe
same-literal : Literal → Literal → Bool
same-literal (nat x) (nat y) = x == y
same-literal (word64 x) (word64 y) = primWord64ToNat x == primWord64ToNat y
same-literal (char x) (char y) = primCharEquality x y
same-literal (string x) (string y) = primStringEquality x y
same-literal (name x) (name y) = primQNameEquality x y
same-literal (meta x) (meta y) = primMetaEquality x y
same-literal (float x) (float y) with primFloatToWord64 x | primFloatToWord64 y
... | just a | just b = primWord64ToNat a == primWord64ToNat b
... | _ | _ = false
same-literal _ _ = false

-- Compare syntax, including binder names, without reducing or solving metas.
mutual
  -- TODO: check vibe
  same-term : Term → Term → Bool
  same-term (var i as) (var j bs) = (i == j) and same-args as bs
  same-term (def x as) (def y bs) = primQNameEquality x y and same-args as bs
  same-term (con x as) (con y bs) = primQNameEquality x y and same-args as bs
  same-term (meta x as) (meta y bs) = primMetaEquality x y and same-args as bs
  same-term (lam v a) (lam w b) = same-info (arginfo v) (arginfo w) and same-abs a b
  same-term (pi a b) (pi c d) = same-arg a c and same-abs b d
  same-term (pat-lam cs as) (pat-lam ds bs) = same-clauses cs ds and same-args as bs
  same-term (lit x) (lit y) = same-literal x y
  same-term (agda-sort x) (agda-sort y) = same-sort x y
  same-term unknown unknown = true
  same-term _ _ = false

  -- TODO: check vibe
  same-sort : Sort → Sort → Bool
  same-sort (set x) (set y) = same-term x y
  same-sort (prop x) (prop y) = same-term x y
  same-sort (lit x) (lit y) = x == y
  same-sort (propLit x) (propLit y) = x == y
  same-sort (inf x) (inf y) = x == y
  same-sort unknown unknown = true
  same-sort _ _ = false

  -- TODO: check vibe
  same-abs : Abs Term → Abs Term → Bool
  same-abs (abs x t) (abs y u) = primStringEquality x y and same-term t u

  -- TODO: check vibe
  same-arg : Arg Term → Arg Term → Bool
  same-arg (arg i t) (arg j u) = same-info i j and same-term t u

  -- TODO: check vibe
  same-args : Args → Args → Bool
  same-args [] [] = true
  same-args (a ∷ as) (b ∷ bs) = same-arg a b and same-args as bs
  same-args _ _ = false

  -- TODO: check vibe
  same-tel : Telescope → Telescope → Bool
  same-tel [] [] = true
  same-tel ((x , a) ∷ xs) ((y , b) ∷ ys) =
    primStringEquality x y and same-arg a b and same-tel xs ys
  same-tel _ _ = false

  -- TODO: check vibe
  same-clauses : List Clause → List Clause → Bool
  same-clauses [] [] = true
  same-clauses (clause a ps t ∷ cs) (clause b qs u ∷ ds) =
    same-tel a b and same-pats ps qs and same-term t u and same-clauses cs ds
  same-clauses (absurd-clause a ps ∷ cs) (absurd-clause b qs ∷ ds) =
    same-tel a b and same-pats ps qs and same-clauses cs ds
  same-clauses _ _ = false

  -- TODO: check vibe
  same-pats : List (Arg Pattern) → List (Arg Pattern) → Bool
  same-pats [] [] = true
  same-pats (arg i p ∷ ps) (arg j q ∷ qs) = same-info i j and same-pat p q and same-pats ps qs
  same-pats _ _ = false

  -- TODO: check vibe
  same-pat : Pattern → Pattern → Bool
  same-pat (con x ps) (con y qs) = primQNameEquality x y and same-pats ps qs
  same-pat (dot t) (dot u) = same-term t u
  same-pat (var i) (var j) = i == j
  same-pat (absurd i) (absurd j) = i == j
  same-pat (lit x) (lit y) = same-literal x y
  same-pat (proj x) (proj y) = primQNameEquality x y
  same-pat _ _ = false
-- END VIBE
