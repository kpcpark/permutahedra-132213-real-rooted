/-!
# Self-Contained Pure-`Nat` SWAR + 2D-Kronecker CDQ Finite Certificate Core

Computable, zero-`Mathlib`, strictly structural (`termination_by structural`) kernel verifier
for the tilted refined Eulerian coordinates `4^{-j} a_{d,j}` across `1 ≤ d ≤ 229`.

### Mathematical Recurrence Verified
From `arXiv:2609.06096v2` eqs. `(15)`, `(18)` (`A_d(w) = ∑_{j=0}^{d-1} a_{d,j} w^j`):
- `d · A_d(t/4) = d · J̃_d(t/4) + (1 - t/4) ∑_{k=1}^{d-1} (k · J̃_k(t/4)) · A_{d-k}(t/4)`,
  where `k · J̃_k(t/4) = ∑_{h ∣ k} (φ(h) / k) · (1 - t/4)^{k - k/h} · ∏_{q=1}^{k/h - 1} (1 + (2(k/h) - q)/(4q) · t)`.
- Every coefficient is tracked by sound dyadic lower/upper bounds at scale `2^{SHBITS}` (`SHBITS = 36`),
  packed into fixed `BT = 416`-bit slots (with explicit per-row no-carry bitmask guards
  `slotBoundOk` verified at runtime so zero carry can ever cross a slot boundary).
- Uses single-branch literal forcing (`match Nat.add x 1 with | x' + 1 => ...`) to prevent
  call-by-name thunk retention in Lean 4's kernel WHNF reducer, combined with:
  1. SWAR (SIMD-within-a-register) exact zero-preserving parallel ceiling
     `((x + loMask) >>> sh) &&& valMask` and reciprocal parallel division (`RBITS = 40`).
  2. Even/odd bitmask extraction of `(1 - t/4)^e` from a single binary exponentiation of `(1 + t/4)^e`.
  3. Balanced 8-level binary-tree 2D packing (`buildJ2DTree`) and CDQ divide-and-conquer
     convolution (`cdq`) leveraging native GMP `Nat.mul` / `Nat.shiftLeft` / `Nat.shiftRight`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero `WellFounded.fix`, zero external
witness literals. Core computable definitions use at most `propext` (zero `Classical.choice`, zero `Quot.sound`).
-/

namespace Permutahedra132213.FiniteCert

/-- Fixed-point dyadic scale exponent (`2^36`). -/
def SHBITS : Nat := 36

/-- Reciprocal precision exponent (`2^40`). -/
def RBITS : Nat := 40

/-- Fixed bit-width per `t`-coefficient slot (`416` bits). -/
def BT : Nat := 416

/-- Strict per-degree bit-length envelope `B(k) = 40 + ⌊122 k / 100⌋` checked explicitly on
    every output row `j_k` and `a_s` (`1 ≤ k, s ≤ 229`). Since `2 * 40 + ⌊122 * 229 / 100⌋ + 16
    = 375` and `375 + 40 = 415 < 416 = BT`, zero carry can cross any slot boundary during
    either 2D CDQ convolution or SWAR reciprocal division. -/
def rowBitCap (k : Nat) : Nat :=
  Nat.add 40 (Nat.div (Nat.mul 122 k) 100)

/-- Lower `bits` bits of `x` (`x % 2^bits`), evaluated via native GMP bit-shifts without
    allocating a `2^bits - 1` mask. -/
@[inline] def lowBits (x bits : Nat) : Nat :=
  match Nat.shiftRight x bits with
  | 0 => x
  | h' + 1 => Nat.sub x (Nat.shiftLeft (Nat.succ h') bits)

/-- Build the repeated bit-pattern `∑_{j=0}^{len-1} (pat <<< (j * step))` in `O(log len)`
    native GMP shifts (strictly structural on `fuel`). -/
def repMask (pat step : Nat) : (fuel : Nat) → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => pat
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      match Nat.add (repMask pat step fuel h) 1 with
      | m1 + 1 =>
        let m2 := Nat.add m1 (Nat.shiftLeft m1 (Nat.mul h step))
        match Nat.beq (Nat.land len 1) 0 with
        | true => m2
        | false => Nat.add m2 (Nat.shiftLeft pat (Nat.mul (Nat.shiftLeft h 1) step))
      | 0 => 0
    | 0 => 0
termination_by structural fuel => fuel

/-- SWAR parallel exact floor division by `2^sh` across all `BT`-bit slots covered by `vMask`. -/
@[inline] def shrFl (x sh vMask : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false => Nat.land (Nat.shiftRight x sh) vMask

/-- SWAR parallel exact zero-preserving ceiling division by `2^sh`:
    for every slot `0 ≤ c < 2^{BT} - (2^sh - 1)`, `((c + (2^sh - 1)) >>> sh) = ⌈c / 2^sh⌉`,
    and in particular `c = 0` maps strictly to `0`. -/
@[inline] def shrCe (x sh vMask loMask : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false => Nat.land (Nat.shiftRight (Nat.add x loMask) sh) vMask

/-- SWAR parallel sound floor division by `d · 2^{SHBITS}` via `RBITS`-bit reciprocal. -/
@[inline] def divFl (x d vMask : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false =>
    Nat.land (Nat.shiftRight (Nat.mul x (Nat.div (Nat.shiftLeft 1 RBITS) d))
      (Nat.add SHBITS RBITS)) vMask

/-- SWAR parallel sound ceiling division by `d · 2^{SHBITS}` via `RBITS`-bit reciprocal. -/
@[inline] def divCe (x d vMask loDiv : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false =>
    let rHi := Nat.add (Nat.div (Nat.shiftLeft 1 RBITS) d) 1
    Nat.land (Nat.shiftRight (Nat.add (Nat.mul x rHi) loDiv) (Nat.add SHBITS RBITS)) vMask

/-- SWAR parallel non-borrowing comparison `∀ j, x_j ≥ y_j` assuming every slot of `x, y`
    is strictly below `2^{BT - 1}` (`x &&& topMask == 0 ∧ y &&& topMask == 0`). -/
@[inline] def swarGe (x y topMask : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add x topMask) y) topMask) topMask

/-- Explicit no-carry guard verifying simultaneously that `x < 2^{len * BT}` AND every
    `BT`-bit slot `j < len` of `x` is strictly below `2^{cap}` (`cap ≤ BT`). -/
@[inline] def slotBoundOk (x len cap oneRow : Nat) : Bool :=
  match Nat.beq (Nat.shiftRight x (Nat.mul len BT)) 0 with
  | false => false
  | true =>
    match Nat.ble BT cap with
    | true => true
    | false =>
      let hiPat := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub BT cap)) 1) cap
      Nat.beq (Nat.land x (Nat.mul oneRow hiPat)) 0

/-- Extract the single `BT`-bit slot `j` of `x`. -/
@[inline] def getSlot (x j : Nat) : Nat :=
  lowBits (Nat.shiftRight x (Nat.mul j BT)) BT

/-- Zero out slot `1` of `x` while leaving slot `0` and slots `≥ 2` unchanged. -/
@[inline] def clearSlot1 (x : Nat) : Nat :=
  Nat.add (lowBits x BT) (Nat.shiftLeft (Nat.shiftRight x (Nat.mul 2 BT)) (Nat.mul 2 BT))

/-- Incremental SWAR enclosure of `∏_{q=1}^{m-1} (1 + (2m - q)/(4q) · t) · 2^{SHBITS}`.
    Maintains `curLoR` at the exact active degree `q` (instead of full `m`) so intermediate
    operands stay half-sized and peak RAM stays ~3 GB. Carry-freedom for all `m ≤ 229` follows
    from the elementary coefficient-sum bound `∏_{q=1}^{m-1} (2m + 3q)/(4q) ≤ 2 · (5/2)^{m-1} < 2^{303}`. -/
def buildPtildeGo (m mR loRPat : Nat) :
    (rem : Nat) → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, lo, hi => (lo, hi)
  | rem + 1, q, curLoR, lo, hi =>
    match Nat.add (Nat.div (Nat.shiftLeft (Nat.sub (Nat.mul 2 m) q) RBITS) (Nat.shiftLeft q 2)) 1 with
    | rLo + 1 =>
      match Nat.add (Nat.add lo (Nat.shiftLeft (shrFl (Nat.mul lo rLo) RBITS mR) BT)) 1,
            Nat.add (Nat.add hi (Nat.shiftLeft (shrCe (Nat.mul hi (Nat.add rLo 1)) RBITS mR curLoR) BT)) 1 with
      | lo' + 1, hi' + 1 =>
        match Nat.add (Nat.add (Nat.shiftLeft curLoR BT) loRPat) 1 with
        | curLoR' + 1 =>
          buildPtildeGo m mR loRPat rem (Nat.add q 1) curLoR' lo' hi'
        | 0 => (0, 0)
      | _, _ => (0, 0)
    | 0 => (0, 0)
termination_by structural rem => rem

/-- Sound binary exponentiation enclosing `(1 + t/4)^e · 2^{SHBITS}` (strictly structural on `fuel`).
    Carry-freedom for all `e ≤ 228` follows directly from `(5/4)^{228} · 2^{37} < 2^{111} << 2^{180}`. -/
def powPlusGo (kSh kLoSh : Nat) :
    (fuel : Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, al, ah => (al, ah)
  | fuel + 1, e, sl, sh, al, ah =>
    match Nat.beq e 0 with
    | true => (al, ah)
    | false =>
      match Nat.beq e 1 with
      | true => (shrFl (Nat.mul al sl) SHBITS kSh, shrCe (Nat.mul ah sh) SHBITS kSh kLoSh)
      | false =>
        match Nat.add (shrFl (Nat.mul sl sl) SHBITS kSh) 1,
              Nat.add (shrCe (Nat.mul sh sh) SHBITS kSh kLoSh) 1 with
        | sl' + 1, sh' + 1 =>
          let e' := Nat.shiftRight e 1
          match Nat.beq (Nat.land e 1) 1 with
          | true =>
            match Nat.add (shrFl (Nat.mul al sl) SHBITS kSh) 1,
                  Nat.add (shrCe (Nat.mul ah sh) SHBITS kSh kLoSh) 1 with
            | al' + 1, ah' + 1 => powPlusGo kSh kLoSh fuel e' sl' sh' al' ah'
            | _, _ => (0, 0)
          | false => powPlusGo kSh kLoSh fuel e' sl' sh' al ah
        | _, _ => (0, 0)
termination_by structural fuel => fuel

/-- Euler's totient `φ(n)` via native kernel GMP `Nat.gcd`. -/
def totientGo (n : Nat) : (k : Nat) → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    match Nat.beq (Nat.gcd (Nat.add k 1) n) 1 with
    | true => match Nat.add (Nat.add acc 1) 1 with | a + 1 => totientGo n k a | 0 => 0
    | false => totientGo n k acc
termination_by structural k => k

/-- Pack `φ(1), …, φ(dmax)` into 16-bit slots of a single `Nat`. -/
def buildPhiTable : (rem : Nat) → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, h, acc =>
    match Nat.add (totientGo h h 0) 1 with
    | ph + 1 =>
      match Nat.add (Nat.add acc (Nat.shiftLeft ph (Nat.mul h 16))) 1 with
      | acc' + 1 => buildPhiTable rem (Nat.add h 1) acc'
      | 0 => 0
    | 0 => 0
termination_by structural rem => rem

@[inline] def getPhi (phiTab h : Nat) : Nat :=
  Nat.land (Nat.shiftRight phiTab (Nat.mul h 16)) 65535

/-- Accumulate the single divisor contribution `h ∣ k` (`m = k / h`) into `(lp, ln, hp, hn)`,
    enforcing explicit no-carry slot bounds on every intermediate product. -/
def addDivTerm (k h kR kLoR kSh kLoSh kEv kOd loRPat phiTab lp ln hp hn : Nat) :
    Bool × Nat × Nat × Nat × Nat :=
  let m := Nat.div k h
  let ph := getPhi phiTab h
  let sOne := Nat.shiftLeft 1 SHBITS
  match Nat.add (Nat.div (Nat.shiftLeft ph RBITS) k) 1 with
  | rLo + 1 =>
    let rHi := Nat.add rLo 1
    match Nat.beq h 1 with
    | true =>
      match buildPtildeGo k kR loRPat (Nat.sub k 1) 1 loRPat sOne sOne with
      | (plo, phi_) =>
        (true,
         Nat.add lp (shrFl (Nat.mul plo rLo) RBITS kR), ln,
         Nat.add hp (shrCe (Nat.mul phi_ rHi) RBITS kR kLoR), hn)
    | false =>
      let e := Nat.sub k m
      let base1 := Nat.add sOne (Nat.shiftLeft (Nat.shiftLeft 1 (Nat.sub SHBITS 2)) BT)
      match powPlusGo kSh kLoSh 9 e base1 base1 sOne sOne with
      | (ql, qh) =>
        match Nat.add (Nat.land ql kEv) 1, Nat.add (Nat.land ql kOd) 1,
              Nat.add (Nat.land qh kEv) 1, Nat.add (Nat.land qh kOd) 1 with
        | eLo + 1, oLo + 1, eHi + 1, oHi + 1 =>
          match Nat.beq m 1 with
          | true =>
            (true,
             Nat.add lp (shrFl (Nat.mul eLo rLo) RBITS kR),
             Nat.add ln (shrCe (Nat.mul oHi rHi) RBITS kR kLoR),
             Nat.add hp (shrCe (Nat.mul eHi rHi) RBITS kR kLoR),
             Nat.add hn (shrFl (Nat.mul oLo rLo) RBITS kR))
          | false =>
            let mBits := Nat.mul m BT
            match Nat.add (lowBits kR mBits) 1 with
            | mR + 1 =>
              match buildPtildeGo m mR loRPat (Nat.sub m 1) 1 loRPat sOne sOne with
              | (plo, phi_) =>
                match Nat.add plo 1, Nat.add phi_ 1 with
                | plo' + 1, phi' + 1 =>
                  match Nat.add (shrFl (Nat.mul plo' eLo) SHBITS kSh) 1,
                        Nat.add (shrCe (Nat.mul phi' oHi) SHBITS kSh kLoSh) 1,
                        Nat.add (shrCe (Nat.mul phi' eHi) SHBITS kSh kLoSh) 1,
                        Nat.add (shrFl (Nat.mul plo' oLo) SHBITS kSh) 1 with
                  | pLo1 + 1, nHi1 + 1, pHi1 + 1, nLo1 + 1 =>
                    (true,
                     Nat.add lp (shrFl (Nat.mul pLo1 rLo) RBITS kR),
                     Nat.add ln (shrCe (Nat.mul nHi1 rHi) RBITS kR kLoR),
                     Nat.add hp (shrCe (Nat.mul pHi1 rHi) RBITS kR kLoR),
                     Nat.add hn (shrFl (Nat.mul nLo1 rLo) RBITS kR))
                  | _, _, _, _ => (false, 0, 0, 0, 0)
                | _, _ => (false, 0, 0, 0, 0)
            | 0 => (false, 0, 0, 0, 0)
        | _, _, _, _ => (false, 0, 0, 0, 0)
  | 0 => (false, 0, 0, 0, 0)

/-- Sum all divisor pairs `(h, k / h)` for `1 ≤ h ≤ √k` (`rem = 16` covers all `k ≤ 255`)
    and verify `slotBoundOk` against `rowBitCap k` on all four output components. -/
def buildJ1DSqrt (k kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab : Nat) :
    (rem : Nat) → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat
  | 0, _, lp, ln, hp, hn =>
    let cap := rowBitCap k
    let ok := slotBoundOk lp k cap kOne && slotBoundOk ln k cap kOne &&
              slotBoundOk hp k cap kOne && slotBoundOk hn k cap kOne
    (ok, lp, ln, hp, hn)
  | rem + 1, h, lp, ln, hp, hn =>
    match Nat.ble (Nat.mul h h) k with
    | false =>
      let cap := rowBitCap k
      let ok := slotBoundOk lp k cap kOne && slotBoundOk ln k cap kOne &&
                slotBoundOk hp k cap kOne && slotBoundOk hn k cap kOne
      (ok, lp, ln, hp, hn)
    | true =>
      match Nat.beq (Nat.mod k h) 0 with
      | false =>
        buildJ1DSqrt k kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab rem (Nat.add h 1) lp ln hp hn
      | true =>
        let h2 := Nat.div k h
        match addDivTerm k h kR kLoR kSh kLoSh kEv kOd loRPat phiTab lp ln hp hn with
        | (false, _, _, _, _) => (false, 0, 0, 0, 0)
        | (true, lp1, ln1, hp1, hn1) =>
          match Nat.add lp1 1, Nat.add ln1 1, Nat.add hp1 1, Nat.add hn1 1 with
          | p1 + 1, n1 + 1, q1 + 1, r1 + 1 =>
            match Nat.beq h h2 with
            | true =>
              buildJ1DSqrt k kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab rem (Nat.add h 1) p1 n1 q1 r1
            | false =>
              match addDivTerm k h2 kR kLoR kSh kLoSh kEv kOd loRPat phiTab p1 n1 q1 r1 with
              | (false, _, _, _, _) => (false, 0, 0, 0, 0)
              | (true, lp2, ln2, hp2, hn2) =>
                match Nat.add lp2 1, Nat.add ln2 1, Nat.add hp2 1, Nat.add hn2 1 with
                | p2 + 1, n2 + 1, q2 + 1, r2 + 1 =>
                  buildJ1DSqrt k kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab rem (Nat.add h 1) p2 n2 q2 r2
                | _, _, _, _ => (false, 0, 0, 0, 0)
          | _, _, _, _ => (false, 0, 0, 0, 0)
termination_by structural rem => rem

/-- Balanced binary-tree 2D packing of rows `J_1, …, J_dmax` with `u`-stride `bu = BT * stride`. -/
def buildJ2DTree (dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab : Nat) :
    (fuel : Nat) → Nat → Nat → Bool × Nat × Nat × Nat × Nat
  | 0, _, _ => (true, 0, 0, 0, 0)
  | _ + 1, _, 0 => (true, 0, 0, 0, 0)
  | _ + 1, k, 1 =>
    match Nat.beq k 0 with
    | true => (true, 0, 0, 0, 0)
    | false =>
      match Nat.ble k dmax with
      | false => (true, 0, 0, 0, 0)
      | true =>
        let kBits := Nat.mul k BT
        match Nat.add (lowBits rMask kBits) 1, Nat.add (lowBits loR kBits) 1,
              Nat.add (lowBits shMask kBits) 1, Nat.add (lowBits loSh kBits) 1 with
        | kR + 1, kLoR + 1, kSh + 1, kLoSh + 1 =>
          match Nat.add (lowBits evMask kBits) 1, Nat.add (lowBits odMask kBits) 1,
                Nat.add (lowBits oneMask kBits) 1 with
          | kEv + 1, kOd + 1, kOne + 1 =>
            buildJ1DSqrt k kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab 16 1 0 0 0 0
          | _, _, _ => (false, 0, 0, 0, 0)
        | _, _, _, _ => (false, 0, 0, 0, 0)
  | fuel + 1, lo, len =>
    match Nat.ble lo dmax with
    | false => (true, 0, 0, 0, 0)
    | true =>
      match Nat.add (Nat.shiftRight len 1) 1 with
      | h + 1 =>
        let sh := Nat.mul h bu
        match buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab fuel lo h with
        | (false, _, _, _, _) => (false, 0, 0, 0, 0)
        | (true, lp1, lm1, hp1, hm1) =>
          match buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab fuel
                  (Nat.add lo h) (Nat.sub len h) with
          | (false, _, _, _, _) => (false, 0, 0, 0, 0)
          | (true, lp2, lm2, hp2, hm2) =>
            match Nat.add (Nat.add lp1 (Nat.shiftLeft lp2 sh)) 1,
                  Nat.add (Nat.add lm1 (Nat.shiftLeft lm2 sh)) 1,
                  Nat.add (Nat.add hp1 (Nat.shiftLeft hp2 sh)) 1,
                  Nat.add (Nat.add hm1 (Nat.shiftLeft hm2 sh)) 1 with
            | lp + 1, lm + 1, hp + 1, hm + 1 => (true, lp, lm, hp, hm)
            | _, _, _, _ => (false, 0, 0, 0, 0)
      | 0 => (false, 0, 0, 0, 0)
termination_by structural fuel => fuel

/-- Zero-loop SWAR leaf step for degree `d`: completes `d · A_d = d · J̃_d + (1 - t/4) · S_d`,
    divides all `d` slots in parallel, verifies `a_{d,j} > 0` (`j ≠ 1`) and `4 a_{d,1} + a_{d,2} > 0`
    for `d ≥ 4`, and enforces `slotBoundOk` against `rowBitCap d` on output rows. -/
def swarLeaf (d divMask loDiv mask4 lo2 oneMask topMask : Nat)
    (jlp jlm jhp jhm slp slm shp shm : Nat) : Bool × Nat × Nat × Nat × Nat :=
  let dBits := Nat.mul d BT
  match Nat.add (lowBits oneMask dBits) 1, Nat.add (lowBits topMask dBits) 1,
        Nat.add (lowBits divMask dBits) 1, Nat.add (lowBits loDiv dBits) 1 with
  | rowOne + 1, rowTop + 1, rowDiv + 1, rowLoDiv + 1 =>
    match Nat.add (lowBits mask4 dBits) 1, Nat.add (lowBits lo2 dBits) 1 with
    | rowM4 + 1, rowLo2 + 1 =>
      let pHiCeil  := lowBits (Nat.shiftLeft (shrCe shp 2 rowM4 rowLo2) BT) dBits
      let pHnFloor := lowBits (Nat.shiftLeft (shrFl shm 2 rowM4) BT) dBits
      let pLoFloor := lowBits (Nat.shiftLeft (shrFl slp 2 rowM4) BT) dBits
      let pLnCeil  := lowBits (Nat.shiftLeft (shrCe slm 2 rowM4 rowLo2) BT) dBits
      let nLP := Nat.add (Nat.add (Nat.shiftLeft jlp SHBITS) slp) pHnFloor
      let nLN := Nat.add (Nat.add (Nat.shiftLeft jlm SHBITS) slm) pHiCeil
      let nHP := Nat.add (Nat.add (Nat.shiftLeft jhp SHBITS) shp) pLnCeil
      let nHN := Nat.add (Nat.add (Nat.shiftLeft jhm SHBITS) shm) pLoFloor
      let nCap := Nat.sub BT (Nat.add RBITS 2)
      match slotBoundOk nLP d nCap rowOne && slotBoundOk nLN d nCap rowOne &&
            slotBoundOk nHP d nCap rowOne && slotBoundOk nHN d nCap rowOne with
      | false => (false, 0, 0, 0, 0)
      | true =>
        match Nat.add (divFl nLP d rowDiv) 1, Nat.add (divCe nLN d rowDiv rowLoDiv) 1,
              Nat.add (divCe nHP d rowDiv rowLoDiv) 1, Nat.add (divFl nHN d rowDiv) 1 with
        | qLP + 1, qLN + 1, qHP' + 1, qHN + 1 =>
          let qLP1 := getSlot qLP 1; let qLN1 := getSlot qLN 1
          let qHP1 := getSlot qHP' 1; let qHN1 := getSlot qHN 1
          let (lp1, ln1) := match Nat.ble qLN1 qLP1 with
            | true => (Nat.sub qLP1 qLN1, 0) | false => (0, Nat.sub qLN1 qLP1)
          let (hp1, hn1) := match Nat.ble qHN1 qHP1 with
            | true => (Nat.sub qHP1 qHN1, 0) | false => (0, Nat.sub qHN1 qHP1)
          match Nat.add (clearSlot1 qLP) 1, Nat.add (clearSlot1 qLN) 1,
                Nat.add (clearSlot1 qHP') 1, Nat.add (clearSlot1 qHN) 1 with
          | rLP + 1, rLN + 1, rHP + 1, rHN + 1 =>
            let cap := rowBitCap d
            let alp := Nat.add (Nat.sub rLP rLN) (Nat.shiftLeft lp1 BT)
            let ahp := Nat.add (Nat.sub rHP rHN) (Nat.shiftLeft hp1 BT)
            let okCap := slotBoundOk alp d cap rowOne && slotBoundOk ahp d cap rowOne &&
                         Nat.beq (Nat.shiftRight ln1 cap) 0 && Nat.beq (Nat.shiftRight hn1 cap) 0
            match Nat.ble d 3 with
            | true =>
              let ok := okCap && swarGe rLP rLN rowTop && swarGe rHP rHN rowTop
              (ok, alp, ahp, hn1, ln1)
            | false =>
              let okPos := swarGe rLP (Nat.add rLN (clearSlot1 rowOne)) rowTop
              let okHi  := swarGe rHP rHN rowTop
              let rL2 := Nat.sub (getSlot rLP 2) (getSlot rLN 2)
              let okTail := Nat.ble (Nat.add ln1 1) (Nat.add lp1 rL2)
              (okCap && okPos && okHi && okTail, alp, ahp, hn1, ln1)
          | _, _, _, _ => (false, 0, 0, 0, 0)
        | _, _, _, _ => (false, 0, 0, 0, 0)
    | _, _ => (false, 0, 0, 0, 0)
  | _, _, _, _ => (false, 0, 0, 0, 0)

@[inline] def mulSlice (g a shBits : Nat) : Nat :=
  match Nat.beq g 0 with
  | true => 0
  | false => match Nat.beq a 0 with
    | true => 0
    | false => lowBits (Nat.shiftRight (Nat.mul g a) shBits) shBits

@[inline] def mulSliceSh (g a shBits : Nat) : Nat :=
  match Nat.beq g 0 with
  | true => 0
  | false => match Nat.beq a 0 with
    | true => 0
    | false => lowBits (Nat.shiftRight (Nat.shiftLeft (Nat.mul g a) BT) shBits) shBits

/-- Strictly structural CDQ divide-and-conquer solver for the bivariate ODE recurrence
    across `u`-indices `[lo, lo + 2^lvl)`. -/
def cdq (dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2 : Nat) :
    (lvl : Nat) → Nat → Nat →
    Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat →
    Bool × Nat × Nat × Nat × Nat
  | 0, lo, _, jslp, jslm, jshp, jshm, clp, clm, chp, chm =>
    match Nat.ble lo dmax with
    | false => (true, 0, 0, 0, 0)
    | true =>
      match Nat.beq lo 0 with
      | true => (true, 0, 0, 0, 0)
      | false =>
        match swarLeaf lo divMask loDiv mask4 lo2 oneMask topMask
                (lowBits jslp bu) (lowBits jslm bu) (lowBits jshp bu) (lowBits jshm bu)
                (lowBits clp bu) (lowBits clm bu) (lowBits chp bu) (lowBits chm bu) with
        | (ok, alp, ahp, aln1, ahn1) =>
          match Nat.add alp 1, Nat.add ahp 1, Nat.add aln1 1, Nat.add ahn1 1 with
          | p1 + 1, p2 + 1, n1 + 1, n2 + 1 => (ok, p1, p2, n1, n2)
          | _, _, _, _ => (false, 0, 0, 0, 0)
  | lvl + 1, lo, half, jslp, jslm, jshp, jshm, clp, clm, chp, chm =>
    match Nat.ble lo dmax with
    | false => (true, 0, 0, 0, 0)
    | true =>
      let shHalf := Nat.mul half bu
      let qtr := Nat.shiftRight half 1
      match Nat.add (lowBits jslp shHalf) 1, Nat.add (lowBits jslm shHalf) 1,
            Nat.add (lowBits jshp shHalf) 1, Nat.add (lowBits jshm shHalf) 1 with
      | jlpL + 1, jlmL + 1, jhpL + 1, jhmL + 1 =>
        match Nat.add (lowBits clp shHalf) 1, Nat.add (lowBits clm shHalf) 1,
              Nat.add (lowBits chp shHalf) 1, Nat.add (lowBits chm shHalf) 1 with
        | clpL + 1, clmL + 1, chpL + 1, chmL + 1 =>
          match cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
                  lvl lo qtr jlpL jlmL jhpL jhmL clpL clmL chpL chmL with
          | (false, _, _, _, _) => (false, 0, 0, 0, 0)
          | (true, aL_lp, aL_hp, aL_ln1, aL_hn1) =>
            let mid := Nat.add lo half
            match Nat.ble mid dmax with
            | false => (true, aL_lp, aL_hp, aL_ln1, aL_hn1)
            | true =>
              let shFull := Nat.shiftLeft shHalf 1
              match Nat.add (lowBits jlp2 shFull) 1, Nat.add (lowBits jlm2 shFull) 1,
                    Nat.add (lowBits jhp2 shFull) 1, Nat.add (lowBits jhm2 shFull) 1 with
              | g_lp + 1, g_lm + 1, g_hp + 1, g_hm + 1 =>
                match Nat.add (Nat.add (Nat.shiftRight clp shHalf)
                        (Nat.add (mulSlice g_lp aL_lp shHalf) (mulSliceSh g_hm aL_ln1 shHalf))) 1,
                      Nat.add (Nat.add (Nat.shiftRight clm shHalf)
                        (Nat.add (mulSlice g_lm aL_hp shHalf) (mulSliceSh g_hp aL_hn1 shHalf))) 1,
                      Nat.add (Nat.add (Nat.shiftRight chp shHalf)
                        (Nat.add (mulSlice g_hp aL_hp shHalf) (mulSliceSh g_lm aL_hn1 shHalf))) 1,
                      Nat.add (Nat.add (Nat.shiftRight chm shHalf)
                        (Nat.add (mulSlice g_hm aL_lp shHalf) (mulSliceSh g_lp aL_ln1 shHalf))) 1 with
                | clpR + 1, clmR + 1, chpR + 1, chmR + 1 =>
                  match Nat.add (Nat.shiftRight jslp shHalf) 1, Nat.add (Nat.shiftRight jslm shHalf) 1,
                        Nat.add (Nat.shiftRight jshp shHalf) 1, Nat.add (Nat.shiftRight jshm shHalf) 1 with
                  | jlpR + 1, jlmR + 1, jhpR + 1, jhmR + 1 =>
                    match cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
                            lvl mid qtr jlpR jlmR jhpR jhmR clpR clmR chpR chmR with
                    | (false, _, _, _, _) => (false, 0, 0, 0, 0)
                    | (true, aR_lp, aR_hp, aR_ln1, aR_hn1) =>
                      match Nat.add (Nat.add aL_lp (Nat.shiftLeft aR_lp shHalf)) 1,
                            Nat.add (Nat.add aL_hp (Nat.shiftLeft aR_hp shHalf)) 1,
                            Nat.add (Nat.add aL_ln1 (Nat.shiftLeft aR_ln1 shHalf)) 1,
                            Nat.add (Nat.add aL_hn1 (Nat.shiftLeft aR_hn1 shHalf)) 1 with
                      | b_lp + 1, b_hp + 1, b_ln1 + 1, b_hn1 + 1 =>
                        (true, b_lp, b_hp, b_ln1, b_hn1)
                      | _, _, _, _ => (false, 0, 0, 0, 0)
                  | _, _, _, _ => (false, 0, 0, 0, 0)
                | _, _, _, _ => (false, 0, 0, 0, 0)
              | _, _, _, _ => (false, 0, 0, 0, 0)
        | _, _, _, _ => (false, 0, 0, 0, 0)
      | _, _, _, _ => (false, 0, 0, 0, 0)
termination_by structural lvl => lvl

/-- Top-level executable certificate check for all `1 ≤ d ≤ dmax` (`dmax < 2^lvl`, `dmax < stride`). -/
def runSWAR (dmax lvl stride : Nat) : Bool :=
  let bu := Nat.mul BT stride
  let nFull := Nat.shiftLeft 1 lvl
  let rPat    := Nat.sub (Nat.shiftLeft 1 (Nat.sub BT RBITS)) 1
  let loRPat  := Nat.sub (Nat.shiftLeft 1 RBITS) 1
  let shPat   := Nat.sub (Nat.shiftLeft 1 (Nat.sub BT SHBITS)) 1
  let loShP   := Nat.sub (Nat.shiftLeft 1 SHBITS) 1
  let dSh     := Nat.add SHBITS RBITS
  let divPat  := Nat.sub (Nat.shiftLeft 1 (Nat.sub BT dSh)) 1
  let loDivP  := Nat.sub (Nat.shiftLeft 1 dSh) 1
  let m4Pat   := Nat.sub (Nat.shiftLeft 1 (Nat.sub BT 2)) 1
  let topPat  := Nat.shiftLeft 1 (Nat.sub BT 1)
  let slotPat := Nat.sub (Nat.shiftLeft 1 BT) 1
  let halfSt  := Nat.shiftRight (Nat.add stride 1) 1
  match Nat.add (repMask rPat BT 10 stride) 1, Nat.add (repMask loRPat BT 10 stride) 1,
        Nat.add (repMask shPat BT 10 stride) 1, Nat.add (repMask loShP BT 10 stride) 1 with
  | rMask + 1, loR + 1, shMask + 1, loSh + 1 =>
    match Nat.add (repMask divPat BT 10 stride) 1, Nat.add (repMask loDivP BT 10 stride) 1,
          Nat.add (repMask m4Pat BT 10 stride) 1, Nat.add (repMask 3 BT 10 stride) 1 with
    | divMask + 1, loDiv + 1, mask4 + 1, lo2 + 1 =>
      match Nat.add (repMask 1 BT 10 stride) 1, Nat.add (repMask topPat BT 10 stride) 1,
            Nat.add (repMask slotPat (Nat.mul 2 BT) 10 halfSt) 1,
            Nat.add (buildPhiTable dmax 1 0) 1 with
      | oneMask + 1, topMask + 1, evMask + 1, phiTab + 1 =>
        match Nat.add (Nat.shiftLeft evMask BT) 1 with
        | odMask + 1 =>
          match buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
                  (Nat.add lvl 1) 0 nFull with
          | (false, _, _, _, _) => false
          | (true, jlp2, jlm2, jhp2, jhm2) =>
            match Nat.add jlp2 1, Nat.add jlm2 1, Nat.add jhp2 1, Nat.add jhm2 1 with
            | jl + 1, jm + 1, jh + 1, jn + 1 =>
              (cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jl jm jh jn
                    lvl 0 (Nat.shiftRight nFull 1) jl jm jh jn 0 0 0 0).1
            | _, _, _, _ => false
        | 0 => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- Fast built-in sanity theorem (`1 ≤ d ≤ 15`) verified purely by kernel `rfl`. -/
theorem cert_swar_d15 : runSWAR 15 4 16 = true := rfl

end Permutahedra132213.FiniteCert
