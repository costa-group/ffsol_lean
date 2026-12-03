import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Primality
import AlejandroPlayground.Basic

/-
PRIMES

goldilocks, secq256r1, pallas, vesta, bn128, grumpkin, bls12377, bls12381
-/

/-Interesting: https://mathlib-initiative.org/playground/primality-/

/- A prime number used in the Goldilocks field -/
def goldilocks_p : ℕ := 18446744069414584321 -- 2^64 - 2^32 + 1

theorem goldilocks_is_prime : Nat.Prime goldilocks_p := by
  unfold goldilocks_p
  primality (cert := .witnesses [
    .lucas {
      root := 7
      /-We can use 7 as a Lucas witness for the primality of p, i.e,
      7 has order p-1 in the multiplicative group of integers modulo p.
      This tactic checks that 7^(p-1) ≡ 1 (mod p), so the order of 7 divides p-1.
      Then to prove that the order is exactly p-1, we need to check that
      7^d ≢ 1 (mod p) for all proper divisors d of p-1. -/
      primeFactors := [2, 3, 5, 17, 257, 65537] -- These are all the factors of p-1
    },
    /- We also need to show that prime factors are actually prime.
    For factors smaller than 1024, it is done automatically via norm_num.
    For the rest, in this case 65537, we have to provide a second certificate. -/
    .lucas {
      root := 3
      primeFactors := [2] -- 65537 - 1 = 65536 = 2^16
    }
  ])

/- A prime number used in the Secp256r1 field -/
def secp256r1_p : ℕ := 115792089210356248762697446949407573530086143415290314195533631308867097853951

theorem secp256r1_is_prime : Nat.Prime secp256r1_p := by
  unfold secp256r1_p
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 17, 257, 641, 1531, 65537, 490463, 6700417,
     835945042244614951780389953367877943453916927241] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 774023187263532362759620327192479577272145303] },
    .lucas { root := 3, primeFactors := [2, 3, 2411, 34282281433, 11290956913871,
     46076956964474543] },
    .lucas { root := 5, primeFactors := [2, 23, 18169, 78283, 704251] },
    .lucas { root := 13, primeFactors := [2, 5, 17, 66417393611] },
    .lucas { root := 6, primeFactors := [2, 5, 53, 173, 197, 3677] },
    .lucas { root := 17, primeFactors := [2, 3, 7, 204061199] },
    .lucas { root := 11, primeFactors := [2, 11, 23, 107, 3769] },
    .lucas { root := 5, primeFactors := [2, 3, 17449] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 313] },
    .lucas { root := 14, primeFactors := [2, 7, 53, 661] },
    .lucas { root := 3, primeFactors := [2, 3, 4349] },
    .lucas { root := 3, primeFactors := [2] },
    .lucas { root := 11, primeFactors := [2, 3, 757] },
    .lucas { root := 14, primeFactors := [2, 3, 727] },
    .lucas { root := 2, primeFactors := [2, 1087] },
    .lucas { root := 7, primeFactors := [2, 3, 157] },
    .lucas { root := 2, primeFactors := [2, 919] },
    .lucas { root := 6, primeFactors := [2, 5, 241] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 17] },
    .lucas { root := 3, primeFactors := [2, 3, 181] }])


/- A prime number used in the Pallas field -/
def pallas_p : ℕ := 28948022309329048855892746252171976963363056481941560715954676764349967630337

theorem pallas_p_is_prime : Nat.Prime pallas_p := by
  unfold pallas_p
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 463, 539204044132271846773,
     8999194758858563409123804352480028797519453] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 2531, 115603, 1197907,
     22160661629, 325086459374267] },
    .lucas { root := 5, primeFactors := [2, 3, 89, 14923, 417677162933] },
    .lucas { root := 2, primeFactors := [2, 509, 413527, 772231] },
    .lucas { root := 2, primeFactors := [2, 59, 1973, 897019] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 41655379] },
    .lucas { root := 2, primeFactors := [2, 3, 6942563] },
    .lucas { root := 2, primeFactors := [2, 11, 17, 19, 977] },
    .lucas { root := 3, primeFactors := [2, 3, 53, 3767] },
    .lucas { root := 2, primeFactors := [2, 3, 149503] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 25741] },
    .lucas { root := 3, primeFactors := [2, 3, 41] },
    .lucas { root := 3, primeFactors := [2, 3, 24917] },
    .lucas { root := 2, primeFactors := [2, 3, 19267] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 13] },
    .lucas { root := 2, primeFactors := [2, 6229] },
    .lucas { root := 3, primeFactors := [2, 3, 13, 19] },
    .lucas { root := 2, primeFactors := [2, 3, 829] },
    .lucas { root := 2, primeFactors := [2, 3, 173] },
    .lucas { root := 5, primeFactors := [2, 7, 269] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 23] },
    .lucas { root := 2, primeFactors := [2, 17, 29] }])


/- A prime number used in the Vesta field -/
def vesta_p : ℕ := 28948022309329048855892746252171976963363056481941647379679742748393362948097

theorem vesta_p_is_prime : Nat.Prime vesta_p := by
  unfold vesta_p
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 1709, 24859, 1690502597179744445941507,
    10427374428728808478656897599072717] },
    .lucas { root := 2, primeFactors := [2, 294793, 4229279, 399082391, 5239247429827] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 4129989133, 5247740253619] },
    .lucas { root := 2, primeFactors := [2, 3, 17, 71, 80513981] },
    .lucas { root := 2, primeFactors := [2, 3, 757, 12149, 31649] },
    .lucas { root := 5, primeFactors := [2, 3, 359, 958679] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 5701177] },
    .lucas { root := 2, primeFactors := [2, 5, 4025699] },
    .lucas { root := 7, primeFactors := [2, 3, 13, 6091] },
    .lucas { root := 13, primeFactors := [2, 827, 2557] },
    .lucas { root := 2, primeFactors := [2, 2012849] },
    .lucas { root := 3, primeFactors := [2, 125803] },
    .lucas { root := 7, primeFactors := [2, 7, 68477] },
    .lucas { root := 10, primeFactors := [2, 3, 71, 173] },
    .lucas { root := 3, primeFactors := [2, 3, 29, 241] },
    .lucas { root := 2, primeFactors := [2, 17, 19, 53] },
    .lucas { root := 3, primeFactors := [2, 23, 43] },
    .lucas { root := 2, primeFactors := [2, 3, 1381] },
    .lucas { root := 2, primeFactors := [2, 3037] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 7, 29] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 2, primeFactors := [2, 3, 71] },
    .lucas { root := 3, primeFactors := [2, 7, 61] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 23] }])


/- A prime number used in the BN128 field -/
def bn128_p : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617

theorem bn128_p_is_prime : Nat.Prime bn128_p := by
  unfold bn128_p
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 13, 29, 983,
    11003, 237073, 405928799, 1670836401704629, 13818364434197438864469338081] },
    .lucas { root := 3, primeFactors := [2, 5, 823, 1593227, 65865678001877903] },
    .lucas { root := 5, primeFactors := [2, 83, 379, 1637, 639533339] },
    .lucas { root := 2, primeFactors := [2, 3, 5156902474397] },
    .lucas { root := 2, primeFactors := [2, 107, 12048837557] },
    .lucas { root := 2, primeFactors := [2, 7, 661, 93001] },
    .lucas { root := 2, primeFactors := [2, 229, 853, 1637] },
    .lucas { root := 22, primeFactors := [2, 11, 3691, 4999] },
    .lucas { root := 2, primeFactors := [2, 19, 41927] },
    .lucas { root := 15, primeFactors := [2, 3, 11, 449] },
    .lucas { root := 14, primeFactors := [2, 3, 5, 31] },
    .lucas { root := 5, primeFactors := [2, 20963] },
    .lucas { root := 2, primeFactors := [2, 47, 223] },
    .lucas { root := 2, primeFactors := [2, 5501] },
    .lucas { root := 2, primeFactors := [2, 5, 11] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 41] },
    .lucas { root := 2, primeFactors := [2, 409] }])


/- A prime number used in the Grumpkin field -/
def grumpkin_p : ℕ := 21888242871839275222246405745257275088696311157297823662689037894645226208583

theorem grumpkin_p_is_prime : Nat.Prime grumpkin_p := by
  unfold grumpkin_p
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 13, 29, 67, 229, 311, 983, 11003,
     405928799, 11465965001, 13427688667394608761327070753331941386769] },
    .lucas { root := 17, primeFactors := [2, 3, 7, 11, 1853641, 4562087,
     173171039, 2480874801745591] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 19, 41, 35385462869] },
    .lucas { root := 2, primeFactors := [2, 7, 1263766531] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 327599] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 13, 911, 3557] },
    .lucas { root := 22, primeFactors := [2, 11, 3691, 4999] },
    .lucas { root := 13, primeFactors := [2, 73, 89, 13327] },
    .lucas { root := 5, primeFactors := [2, 17, 109, 1231] },
    .lucas { root := 17, primeFactors := [2, 3, 5, 19, 271] },
    .lucas { root := 19, primeFactors := [2, 19, 37, 233] },
    .lucas { root := 3, primeFactors := [2, 3, 2221] },
    .lucas { root := 2, primeFactors := [2, 5501] },
    .lucas { root := 2, primeFactors := [2, 5, 11] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 41] },
    .lucas { root := 2, primeFactors := [2, 7, 127] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 37] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

/- A prime number used in the BLS12377 field -/
def bls12377_p : ℕ := 8444461749428370424248824938781546531375899335154063827935233455917409239041

theorem bls12377_is_prime : Nat.Prime bls12377_p := by
  unfold bls12377_p
  primality (cert := .witnesses [
    .lucas { root := 22, primeFactors := [2, 3, 5, 7, 13, 499, 958612291309063373,
    9586122913090633729] },
    .lucas { root := 11, primeFactors := [2, 3, 7, 13, 499] },
    .lucas { root := 2, primeFactors := [2, 29, 167, 49484425527001] },
    .lucas { root := 14, primeFactors := [2, 3, 5, 1832756501] },
    .lucas { root := 2, primeFactors := [2, 5, 29, 126397] },
    .lucas { root := 5, primeFactors := [2, 3, 3511] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

/- A prime number used in the BLS12381 field -/
def bls12381_p : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem bls12381_is_prime : Nat.Prime bls12381_p := by
  unfold bls12381_p
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 11, 19, 10177, 125527, 859267, 906349,
     2508409, 2529403, 52437899, 254760293] },
    .lucas { root := 2, primeFactors := [2, 63690073] },
    .lucas { root := 7, primeFactors := [2, 3, 2653753] },
    .lucas { root := 2, primeFactors := [2, 43, 609743] },
    .lucas { root := 5, primeFactors := [2, 3, 110573] },
    .lucas { root := 2, primeFactors := [2, 3, 23, 18329] },
    .lucas { root := 11, primeFactors := [2, 3, 7, 79] },
    .lucas { root := 2, primeFactors := [2, 3, 47, 1607] },
    .lucas { root := 2, primeFactors := [2, 3, 47737] },
    .lucas { root := 5, primeFactors := [2, 7, 97, 449] },
    .lucas { root := 5, primeFactors := [2, 3, 20921] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 359] },
    .lucas { root := 5, primeFactors := [2, 3, 13, 17] },
    .lucas { root := 3, primeFactors := [2, 5, 523] },
    .lucas { root := 3, primeFactors := [2, 29, 79] },
    .lucas { root := 7, primeFactors := [2, 3, 53] },
    .lucas { root := 5, primeFactors := [2, 11, 73] }])

def knownPrimes : List pConfig :=
  [ { p := goldilocks_p, p_prime := goldilocks_is_prime }
  , { p := secp256r1_p, p_prime := secp256r1_is_prime }
  , { p := pallas_p, p_prime := pallas_p_is_prime }
  , { p := vesta_p, p_prime := vesta_p_is_prime }
  , { p := bn128_p, p_prime := bn128_p_is_prime }
  , { p := grumpkin_p, p_prime := grumpkin_p_is_prime }
  , { p := bls12377_p, p_prime := bls12377_is_prime }
  , { p := bls12381_p, p_prime := bls12381_is_prime }
  ]

def knownPrime (p : Nat) : Option pConfig :=
  knownPrimes.find? (fun c => c.p == p)
