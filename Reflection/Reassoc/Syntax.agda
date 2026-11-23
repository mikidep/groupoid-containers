module Reflection.Reassoc.Syntax where

open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Data.List.Base using ([]; _∷_; List)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Agda.Builtin.Reflection as R

private
  sameNat : ℕ → ℕ → Bool
  sameNat zero zero = true
  sameNat (suc n) (suc m) = sameNat n m
  sameNat _ _ = false

  sameVisibility : R.Visibility → R.Visibility → Bool
  sameVisibility R.visible R.visible = true
  sameVisibility R.hidden R.hidden = true
  sameVisibility R.instance′ R.instance′ = true
  sameVisibility _ _ = false

  sameModality : R.Modality → R.Modality → Bool
  sameModality (R.modality R.relevant R.quantity-ω) (R.modality R.relevant R.quantity-ω) = true
  sameModality (R.modality R.relevant R.quantity-0) (R.modality R.relevant R.quantity-0) = true
  sameModality (R.modality R.irrelevant R.quantity-ω) (R.modality R.irrelevant R.quantity-ω) = true
  sameModality (R.modality R.irrelevant R.quantity-0) (R.modality R.irrelevant R.quantity-0) = true
  sameModality _ _ = false

  sameInfo : R.ArgInfo → R.ArgInfo → Bool
  sameInfo (R.arg-info v m) (R.arg-info v′ m′) =
    sameVisibility v v′ and sameModality m m′

  -- A conservative syntactic comparison, not a decision of definitional
  -- equality. In particular, never unfold definitions or solve metas here.
  -- Unsupported syntax and exhausted fuel simply miss the optimization.
  mutual
    sameTerm : ℕ → R.Term → R.Term → Bool
    sameTerm zero _ _ = false
    sameTerm (suc fuel) (R.var n as) (R.var m bs) =
      sameNat n m and sameArgs fuel as bs
    sameTerm (suc fuel) (R.def n as) (R.def m bs) =
      R.primQNameEquality n m and sameArgs fuel as bs
    sameTerm (suc fuel) (R.con n as) (R.con m bs) =
      R.primQNameEquality n m and sameArgs fuel as bs
    sameTerm (suc fuel) (R.lam v (R.abs _ p)) (R.lam w (R.abs _ q)) =
      sameVisibility v w and sameTerm fuel p q
    sameTerm (suc fuel) (R.pi a (R.abs _ p)) (R.pi b (R.abs _ q)) =
      sameArg fuel a b and sameTerm fuel p q
    sameTerm (suc fuel) (R.agda-sort s) (R.agda-sort t) = sameSort fuel s t
    sameTerm (suc _) (R.lit (R.nat n)) (R.lit (R.nat m)) = sameNat n m
    sameTerm (suc _) (R.lit (R.name n)) (R.lit (R.name m)) = R.primQNameEquality n m
    sameTerm _ _ _ = false

    sameSort : ℕ → R.Sort → R.Sort → Bool
    sameSort fuel (R.set p) (R.set q) = sameTerm fuel p q
    sameSort fuel (R.prop p) (R.prop q) = sameTerm fuel p q
    sameSort _ (R.lit n) (R.lit m) = sameNat n m
    sameSort _ (R.propLit n) (R.propLit m) = sameNat n m
    sameSort _ (R.inf n) (R.inf m) = sameNat n m
    sameSort _ _ _ = false

    sameArg : ℕ → R.Arg R.Term → R.Arg R.Term → Bool
    sameArg fuel (R.arg i p) (R.arg j q) =
      sameInfo i j and sameTerm fuel p q

    sameArgs : ℕ → List (R.Arg R.Term) → List (R.Arg R.Term) → Bool
    sameArgs _ [] [] = true
    sameArgs fuel (p ∷ ps) (q ∷ qs) = sameArg fuel p q and sameArgs fuel ps qs
    sameArgs _ _ _ = false

sameSyntax : R.Term → R.Term → Bool
sameSyntax = sameTerm 256
