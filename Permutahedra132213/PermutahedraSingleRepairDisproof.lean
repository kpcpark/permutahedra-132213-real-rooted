import Permutahedra132213.PermutahedraSingleRepairTails

/-!
# Finite Kronecker-Packed `rfl` Certificate & Full `MainTheorem2Statement`

Completes the disproof of the `arXiv:2609.06096v2` (de Castro, flat `v2` numbering) §10
single-repair route (`MainTheorem2Statement`), importing:
- `PermutahedraSingleRepairBase`: harmonic/ODE identities and general asymptotics
  (clauses 6, 7, 8 of `MainTheorem2Statement`),
- `PermutahedraSingleRepairTails`: elementary analytic tails `a_{d,1} < 0` for `d ≥ 305`
  (`d1_el = 305`) and `a_{d,3} < 0` for `d ≥ 1820`.

Uses a Lo-only `SHIFT = 64` 1D Kronecker-packed pure-`Nat` `rfl` certificate on `1 ≤ d ≤ 1819`
with explicit uniform integer error slacks (`slot_mul_poly` from `PermutahedraFiniteCert`)
and node-level `lowBits` trimming in `sumKTree`.
-/

namespace Permutahedra132213.SingleRepairDisproof

open Finset Polynomial Permutahedra132213.FiniteCert
  Permutahedra132213.RepairCone

/-! ### 4. Pure-`Nat` `SHIFT = 64` Lo-Only 1D Kronecker Certificate (`1 ≤ d ≤ 1819`) -/

private def SH_S : ℕ := 64
private def ONE_S : ℕ := Nat.shiftLeft 1 64
private def W_S : ℕ := 160
private def HW_S : ℕ := 96
private def PW_S : ℕ := 20
private def NMAX_S : ℕ := 1819
private def MMAX_S : ℕ := 909
private def NM_S : ℕ := 1818
private def FUEL_S : ℕ := 12

private def EH_S : ℕ := 2000
private def EG1_S : ℕ := 1024
private def EG2_S : ℕ := 20000
private def EG3_S : ℕ := 200000000
private def EK1_S : ℕ := 20000
private def EK2_S : ℕ := 250000
private def EK3_S : ℕ := 2100000000
private def EC1_S : ℕ := 40000000
private def EP2_S : ℕ := 500000000
private def EP3_S : ℕ := 4000000000000
private def ES2_S : ℕ := 150000000000
private def EC1K2_S : ℕ := 4500000000000
private def EK1S2_S : ℕ := 550000000000000
private def EC2_S : ℕ := 76000000000
private def EC3_S : ℕ := 101000000000000

private def mulFlS (a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) SH_S
private def shrWS (x vMask : ℕ) : ℕ := Nat.land (Nat.shiftRight x SH_S) vMask

private def stripP (n p : ℕ) : (fuel : ℕ) → ℕ
  | 0 => n
  | fuel + 1 =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => stripP (Nat.div n p) p fuel
    | false => n
termination_by structural fuel => fuel

private def phiLoop (n res d : ℕ) : (fuel : ℕ) → ℕ
  | 0 => res
  | fuel + 1 =>
    match Nat.ble (Nat.mul d d) n with
    | false =>
      match Nat.ble 2 n with
      | true => Nat.sub res (Nat.div res n)
      | false => res
    | true =>
      match Nat.beq (Nat.mod n d) 0 with
      | true =>
        phiLoop (stripP (Nat.div n d) d 12) (Nat.sub res (Nat.div res d)) (Nat.add d 2) fuel
      | false => phiLoop n res (Nat.add d 2) fuel
termination_by structural fuel => fuel

private def phiFast (n : ℕ) : ℕ :=
  match Nat.beq n 0 with
  | true => 0
  | false =>
    match Nat.beq (Nat.land n 1) 0 with
    | true => phiLoop (stripP (Nat.shiftRight n 1) 2 12) (Nat.shiftRight n 1) 3 22
    | false => phiLoop n n 3 22

private def packTree (w : ℕ) (f : ℕ → ℕ) (lo : ℕ) : (fuel : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => f lo
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      match Nat.add (packTree w f lo fuel h) 1,
            Nat.add (packTree w f (Nat.add lo h) fuel (Nat.sub len h)) 1 with
      | a + 1, b + 1 => Nat.add a (Nat.shiftLeft b (Nat.mul h w))
      | _, _ => 0
    | 0 => 0
termination_by structural fuel => fuel

private def phiSumTree (lo : ℕ) : (fuel : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 =>
    let step := Nat.mul lo PW_S
    let cnt := Nat.div MMAX_S lo
    match Nat.add (repMask (phiFast lo) step FUEL_S cnt) 1 with
    | m + 1 => Nat.shiftLeft m step
    | 0 => 0
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      match Nat.add (phiSumTree lo fuel h) 1,
            Nat.add (phiSumTree (Nat.add lo h) fuel (Nat.sub len h)) 1 with
      | a + 1, b + 1 => Nat.add a b
      | _, _ => 0
    | 0 => 0
termination_by structural fuel => fuel

private def checkPhiCert : Bool :=
  Nat.beq (phiSumTree 1 FUEL_S MMAX_S) (packTree PW_S id 0 FUEL_S (Nat.add MMAX_S 1))

private def spreadNat (gw step : ℕ) (g : ℕ) : (fuel : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => lowBits g gw
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      let cut := Nat.mul h gw
      match Nat.add (lowBits g cut) 1, Nat.add (Nat.shiftRight g cut) 1 with
      | gL + 1, gH + 1 =>
        match Nat.add (spreadNat gw step gL fuel h) 1,
              Nat.add (spreadNat gw step gH fuel (Nat.sub len h)) 1 with
        | a + 1, b + 1 => Nat.add a (Nat.shiftLeft b (Nat.mul h step))
        | _, _ => 0
      | _, _ => 0
    | 0 => 0
termination_by structural fuel => fuel

private def gCell (q m a b c : ℕ) : ℕ :=
  match q with
  | 1 => Nat.div a m
  | 2 => Nat.shiftRight (Nat.sub (mulFlS a a) (Nat.add b EH_S)) 1
  | _ =>
    let sq := mulFlS a a
    let num := Nat.add (mulFlS sq a) (Nat.shiftLeft c 1)
    let crU := Nat.mul 3 (Nat.add (mulFlS a b) 22002)
    Nat.mul m (Nat.div (Nat.sub num crU) 6)

private def buildGTree (q lo h1 h2 h3 : ℕ) : (fuel : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => gCell q lo (lowBits h1 HW_S) (lowBits h2 HW_S) (lowBits h3 HW_S)
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      let cut := Nat.mul h HW_S
      match Nat.add (lowBits h1 cut) 1, Nat.add (Nat.shiftRight h1 cut) 1,
            Nat.add (lowBits h2 cut) 1, Nat.add (Nat.shiftRight h2 cut) 1,
            Nat.add (lowBits h3 cut) 1, Nat.add (Nat.shiftRight h3 cut) 1 with
      | h1L + 1, h1H + 1, h2L + 1, h2H + 1, h3L + 1, h3H + 1 =>
        match Nat.add (buildGTree q lo h1L h2L h3L fuel h) 1,
              Nat.add (buildGTree q (Nat.add lo h) h1H h2H h3H fuel (Nat.sub len h)) 1 with
        | l + 1, r + 1 => Nat.add l (Nat.shiftLeft r (Nat.mul h HW_S))
        | _, _ => 0
      | _, _, _, _, _, _ => 0
    | 0 => 0
termination_by structural fuel => fuel

/-- Node-trimmed `sumKTree`: slices `g` down to `(NMAX_S / (lo + h) - 1) * HW_S` on the right
    child so higher `h` subtrees operate on tiny `Nat`s in the kernel. -/
private def sumKTree (g lo : ℕ) : (fuel : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 =>
    match Nat.sub (Nat.div NMAX_S lo) 1 with
    | 0 => 0
    | cnt =>
      let wh := Nat.div (Nat.mul (phiFast lo) ONE_S) (Nat.mul lo lo)
      let step := Nat.mul lo W_S
      match Nat.add (lowBits g (Nat.mul cnt HW_S)) 1 with
      | gSlice + 1 =>
        match Nat.add (spreadNat HW_S step gSlice FUEL_S cnt) 1 with
        | sp + 1 => Nat.shiftLeft (Nat.mul wh sp) (Nat.shiftLeft step 1)
        | 0 => 0
      | 0 => 0
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      let loR := Nat.add lo h
      let cntR := Nat.sub (Nat.div NMAX_S loR) 1
      match Nat.add (lowBits g (Nat.mul cntR HW_S)) 1 with
      | gR + 1 =>
        match Nat.add (sumKTree g lo fuel h) 1,
              Nat.add (sumKTree gR loR fuel (Nat.sub len h)) 1 with
        | a + 1, b + 1 => Nat.add a b
        | _, _ => 0
      | 0 => 0
    | 0 => 0
termination_by structural fuel => fuel

private def checkRow (d vk1 vk2 vc1 vp2 vp3 vs2 vck vks : ℕ) : Bool :=
  let okB :=
    Nat.ble vk1 (Nat.mul 2 ONE_S) &&
    Nat.ble vk2 (Nat.mul 60 ONE_S) &&
    Nat.ble vc1 (Nat.mul 80 ONE_S) &&
    Nat.ble vs2 (Nat.mul 5000 ONE_S)
  let okA1 :=
    match Nat.ble 7 d && Nat.ble d 304 with
    | true => Nat.ble (Nat.add (Nat.mul 2 (Nat.add vc1 EC1_S)) 1) (Nat.mul (Nat.sub d 1) ONE_S)
    | false => true
  let okA3 :=
    match Nat.ble 4 d with
    | true =>
      let ch3 := Nat.div (Nat.mul (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) (Nat.sub d 3)) 6
      let ch2 := Nat.div (Nat.mul (Nat.sub d 2) (Nat.sub d 3)) 2
      let c2L := Nat.add vp2 (Nat.shiftRight vs2 1)
      let c3L := Nat.add (Nat.add vp3 vck) (Nat.div vks 6)
      match Nat.ble d 1214 with
      | true =>
        Nat.ble
          (Nat.add (Nat.add (Nat.mul ch3 ONE_S) (Nat.mul (Nat.mul 4 (Nat.sub d 3)) (Nat.add c2L EC2_S))) 1)
          (Nat.add (Nat.mul (Nat.mul 2 ch2) vc1) (Nat.mul 8 c3L))
      | false =>
        Nat.ble
          (Nat.add (Nat.add (Nat.mul (Nat.mul 2 ch2) (Nat.add vc1 EC1_S)) (Nat.mul 8 (Nat.add c3L EC3_S))) 1)
          (Nat.add (Nat.mul ch3 ONE_S) (Nat.mul (Nat.mul 4 (Nat.sub d 3)) c2L))
    | false => true
  okB && okA1 && okA3

private def checkSignTree (lo k1 k2 c1 p2 p3 s2 c1k2 k1s2 : ℕ) : (fuel : ℕ) → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | _ + 1, 1 =>
    checkRow lo (lowBits k1 W_S) (lowBits k2 W_S) (lowBits c1 W_S) (lowBits p2 W_S)
      (lowBits p3 W_S) (lowBits s2 W_S) (lowBits c1k2 W_S) (lowBits k1s2 W_S)
  | fuel + 1, len =>
    match Nat.add (Nat.shiftRight len 1) 1 with
    | h + 1 =>
      let cut := Nat.mul h W_S
      match Nat.add (lowBits k1 cut) 1, Nat.add (Nat.shiftRight k1 cut) 1,
            Nat.add (lowBits k2 cut) 1, Nat.add (Nat.shiftRight k2 cut) 1,
            Nat.add (lowBits c1 cut) 1, Nat.add (Nat.shiftRight c1 cut) 1,
            Nat.add (lowBits p2 cut) 1, Nat.add (Nat.shiftRight p2 cut) 1 with
      | k1L + 1, k1H + 1, k2L + 1, k2H + 1, c1L + 1, c1H + 1, p2L + 1, p2H + 1 =>
        match Nat.add (lowBits p3 cut) 1, Nat.add (Nat.shiftRight p3 cut) 1,
              Nat.add (lowBits s2 cut) 1, Nat.add (Nat.shiftRight s2 cut) 1,
              Nat.add (lowBits c1k2 cut) 1, Nat.add (Nat.shiftRight c1k2 cut) 1,
              Nat.add (lowBits k1s2 cut) 1, Nat.add (Nat.shiftRight k1s2 cut) 1 with
        | p3L + 1, p3H + 1, s2L + 1, s2H + 1, ckL + 1, ckH + 1, ksL + 1, ksH + 1 =>
          checkSignTree lo k1L k2L c1L p2L p3L s2L ckL ksL fuel h &&
          checkSignTree (Nat.add lo h) k1H k2H c1H p2H p3H s2H ckH ksH fuel (Nat.sub len h)
        | _, _, _, _, _, _, _, _ => false
      | _, _, _, _, _, _, _, _ => false
    | 0 => false
termination_by structural fuel => fuel

private def onesH_S : ℕ := repMask 1 HW_S FUEL_S NM_S
private def onesW_S : ℕ := repMask 1 W_S FUEL_S (NMAX_S + 1)
private def vMask_S : ℕ := repMask (Nat.sub (Nat.shiftLeft 1 (Nat.sub W_S SH_S)) 1) W_S FUEL_S (NMAX_S + 1)

private def h1L_S : ℕ := lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S r) 1 FUEL_S NM_S) onesH_S) (NM_S * HW_S)
private def h2L_S : ℕ := lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S (Nat.mul r r)) 1 FUEL_S NM_S) onesH_S) (NM_S * HW_S)
private def h3L_S : ℕ := lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S (Nat.mul (Nat.mul r r) r)) 1 FUEL_S NM_S) onesH_S) (NM_S * HW_S)

private def g1L_S : ℕ := buildGTree 1 2 h1L_S 0 0 FUEL_S NM_S
private def g2L_S : ℕ := buildGTree 2 2 h1L_S h2L_S 0 FUEL_S NM_S
private def g3L_S : ℕ := buildGTree 3 2 h1L_S h2L_S h3L_S FUEL_S NM_S

private def k1L_S : ℕ := shrWS (sumKTree g1L_S 1 FUEL_S MMAX_S) vMask_S
private def k2L_S : ℕ := shrWS (sumKTree g2L_S 1 FUEL_S MMAX_S) vMask_S
private def k3L_S : ℕ := shrWS (sumKTree g3L_S 1 FUEL_S MMAX_S) vMask_S

private def c1L_S : ℕ := lowBits (Nat.mul k1L_S onesW_S) ((NMAX_S + 1) * W_S)
private def p2L_S : ℕ := lowBits (Nat.mul k2L_S onesW_S) ((NMAX_S + 1) * W_S)
private def p3L_S : ℕ := lowBits (Nat.mul k3L_S onesW_S) ((NMAX_S + 1) * W_S)

private def s2L_S : ℕ := shrWS (lowBits (Nat.mul c1L_S k1L_S) ((NMAX_S + 1) * W_S)) vMask_S
private def c1k2L_S : ℕ := shrWS (lowBits (Nat.mul c1L_S k2L_S) ((NMAX_S + 1) * W_S)) vMask_S
private def k1s2L_S : ℕ := shrWS (lowBits (Nat.mul k1L_S s2L_S) ((NMAX_S + 1) * W_S)) vMask_S

/-- Monolithic strict-forced evaluator for fast kernel `rfl` reduction (definitionally equal to
    `checkSignTree 0 k1L_S k2L_S c1L_S p2L_S p3L_S s2L_S c1k2L_S k1s2L_S FUEL_S (NMAX_S + 1)`). -/
private def checkA1A3Cert : Bool :=
  let totH := Nat.mul NM_S HW_S
  let totW := Nat.mul (Nat.add NMAX_S 1) W_S
  match Nat.add (repMask 1 HW_S FUEL_S NM_S) 1,
        Nat.add (repMask (Nat.sub (Nat.shiftLeft 1 (Nat.sub W_S SH_S)) 1) W_S FUEL_S (Nat.add NMAX_S 1)) 1,
        Nat.add (repMask 1 W_S FUEL_S (Nat.add NMAX_S 1)) 1 with
  | oH + 1, vM + 1, oW + 1 =>
    match Nat.add (lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S r) 1 FUEL_S NM_S) oH) totH) 1,
          Nat.add (lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S (Nat.mul r r)) 1 FUEL_S NM_S) oH) totH) 1,
          Nat.add (lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S (Nat.mul (Nat.mul r r) r)) 1 FUEL_S NM_S) oH) totH) 1 with
    | h1 + 1, h2 + 1, h3 + 1 =>
      match Nat.add (buildGTree 1 2 h1 0 0 FUEL_S NM_S) 1,
            Nat.add (buildGTree 2 2 h1 h2 0 FUEL_S NM_S) 1,
            Nat.add (buildGTree 3 2 h1 h2 h3 FUEL_S NM_S) 1 with
      | g1 + 1, g2 + 1, g3 + 1 =>
        match Nat.add (shrWS (sumKTree g1 1 FUEL_S MMAX_S) vM) 1,
              Nat.add (shrWS (sumKTree g2 1 FUEL_S MMAX_S) vM) 1,
              Nat.add (shrWS (sumKTree g3 1 FUEL_S MMAX_S) vM) 1 with
        | k1 + 1, k2 + 1, k3 + 1 =>
          match Nat.add (lowBits (Nat.mul k1 oW) totW) 1,
                Nat.add (lowBits (Nat.mul k2 oW) totW) 1,
                Nat.add (lowBits (Nat.mul k3 oW) totW) 1 with
          | c1 + 1, p2 + 1, p3 + 1 =>
            match Nat.add (shrWS (lowBits (Nat.mul c1 k1) totW) vM) 1 with
            | s2 + 1 =>
              match Nat.add (shrWS (lowBits (Nat.mul c1 k2) totW) vM) 1,
                    Nat.add (shrWS (lowBits (Nat.mul k1 s2) totW) vM) 1 with
              | ck + 1, ks + 1 =>
                checkSignTree 0 k1 k2 c1 p2 p3 s2 ck ks FUEL_S (Nat.add NMAX_S 1)
              | _, _ => false
            | 0 => false
          | _, _, _ => false
        | _, _, _ => false
      | _, _, _ => false
    | _, _, _ => false
  | _, _, _ => false

private lemma checkPhiCert_true : checkPhiCert = true := rfl

set_option maxHeartbeats 4000000 in
private lemma checkA1A3Cert_true : checkA1A3Cert = true := rfl

private lemma checkSignTree_S_true :
    checkSignTree 0 k1L_S k2L_S c1L_S p2L_S p3L_S s2L_S c1k2L_S k1s2L_S FUEL_S (NMAX_S + 1) = true := by
  have heq : checkA1A3Cert =
      checkSignTree 0 k1L_S k2L_S c1L_S p2L_S p3L_S s2L_S c1k2L_S k1s2L_S FUEL_S (NMAX_S + 1) := by
    have hstep : ∀ oH vM oW h1 h2 h3 g1 g2 g3 k1 k2 k3 c1 p2 p3 s2 ck ks : ℕ,
        oH = onesH_S → vM = vMask_S → oW = onesW_S →
        h1 = lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S r) 1 FUEL_S NM_S) oH) (Nat.mul NM_S HW_S) →
        h2 = lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S (Nat.mul r r)) 1 FUEL_S NM_S) oH) (Nat.mul NM_S HW_S) →
        h3 = lowBits (Nat.mul (packTree HW_S (fun r => Nat.div ONE_S (Nat.mul (Nat.mul r r) r)) 1 FUEL_S NM_S) oH) (Nat.mul NM_S HW_S) →
        g1 = buildGTree 1 2 h1 0 0 FUEL_S NM_S →
        g2 = buildGTree 2 2 h1 h2 0 FUEL_S NM_S →
        g3 = buildGTree 3 2 h1 h2 h3 FUEL_S NM_S →
        k1 = shrWS (sumKTree g1 1 FUEL_S MMAX_S) vM →
        k2 = shrWS (sumKTree g2 1 FUEL_S MMAX_S) vM →
        k3 = shrWS (sumKTree g3 1 FUEL_S MMAX_S) vM →
        c1 = lowBits (Nat.mul k1 oW) (Nat.mul (Nat.add NMAX_S 1) W_S) →
        p2 = lowBits (Nat.mul k2 oW) (Nat.mul (Nat.add NMAX_S 1) W_S) →
        p3 = lowBits (Nat.mul k3 oW) (Nat.mul (Nat.add NMAX_S 1) W_S) →
        s2 = shrWS (lowBits (Nat.mul c1 k1) (Nat.mul (Nat.add NMAX_S 1) W_S)) vM →
        ck = shrWS (lowBits (Nat.mul c1 k2) (Nat.mul (Nat.add NMAX_S 1) W_S)) vM →
        ks = shrWS (lowBits (Nat.mul k1 s2) (Nat.mul (Nat.add NMAX_S 1) W_S)) vM →
        checkSignTree 0 k1 k2 c1 p2 p3 s2 ck ks FUEL_S (Nat.add NMAX_S 1) =
          checkSignTree 0 k1L_S k2L_S c1L_S p2L_S p3L_S s2L_S c1k2L_S k1s2L_S FUEL_S (NMAX_S + 1) := by
      intro oH vM oW h1 h2 h3 g1 g2 g3 k1 k2 k3 c1 p2 p3 s2 ck ks
        hoH hvM hoW hh1 hh2 hh3 hg1 hg2 hg3 hk1 hk2 hk3 hc1 hp2 hp3 hs2 hck hks
      have : h1 = h1L_S := by rw [hh1, hoH]; rfl
      have : h2 = h2L_S := by rw [hh2, hoH]; rfl
      have : h3 = h3L_S := by rw [hh3, hoH]; rfl
      have : g1 = g1L_S := by rw [hg1, ‹h1 = h1L_S›]; rfl
      have : g2 = g2L_S := by rw [hg2, ‹h1 = h1L_S›, ‹h2 = h2L_S›]; rfl
      have : g3 = g3L_S := by rw [hg3, ‹h1 = h1L_S›, ‹h2 = h2L_S›, ‹h3 = h3L_S›]; rfl
      have : k1 = k1L_S := by rw [hk1, ‹g1 = g1L_S›, hvM]; rfl
      have : k2 = k2L_S := by rw [hk2, ‹g2 = g2L_S›, hvM]; rfl
      have : k3 = k3L_S := by rw [hk3, ‹g3 = g3L_S›, hvM]; rfl
      have : c1 = c1L_S := by rw [hc1, ‹k1 = k1L_S›, hoW]; rfl
      have : p2 = p2L_S := by rw [hp2, ‹k2 = k2L_S›, hoW]; rfl
      have : p3 = p3L_S := by rw [hp3, ‹k3 = k3L_S›, hoW]; rfl
      have : s2 = s2L_S := by rw [hs2, ‹c1 = c1L_S›, ‹k1 = k1L_S›, hvM]; rfl
      have : ck = c1k2L_S := by rw [hck, ‹c1 = c1L_S›, ‹k2 = k2L_S›, hvM]; rfl
      have : ks = k1s2L_S := by rw [hks, ‹k1 = k1L_S›, ‹s2 = s2L_S›, hvM]; rfl
      rw [‹k1 = k1L_S›, ‹k2 = k2L_S›, ‹c1 = c1L_S›, ‹p2 = p2L_S›, ‹p3 = p3L_S›,
        ‹s2 = s2L_S›, ‹ck = c1k2L_S›, ‹ks = k1s2L_S›, nat_add']
    unfold checkA1A3Cert
    dsimp only
    exact hstep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [← heq]; exact checkA1A3Cert_true

private lemma one_s_eq : ONE_S = 2 ^ SH_S := by decide
private lemma one_s_pos : 0 < ONE_S := by decide
private lemma one_s_q_pos : (0 : ℚ) < (ONE_S : ℚ) := Nat.cast_pos.2 one_s_pos

private lemma slot_shift_mul (w x h j : ℕ) :
    slot w (Nat.shiftRight x (h * w)) j = slot w x (j + h) := by
  unfold slot; rw [nat_shr, Nat.div_div_eq_div_mul, ← pow_add,
    show h * w + j * w = (j + h) * w by ring]

private lemma slot_shrWS {x j : ℕ} (hj : j ≤ NMAX_S) :
    slot W_S (shrWS x vMask_S) j = slot W_S x j / 2 ^ SH_S := by
  unfold shrWS vMask_S
  have hv := slot_repMask (pat := 2 ^ (W_S - SH_S) - 1) (step := W_S) (fuel := FUEL_S)
    (len := NMAX_S + 1) (by decide) (by decide) j
  have hpat : Nat.sub (Nat.shiftLeft 1 (Nat.sub W_S SH_S)) 1 = 2 ^ (W_S - SH_S) - 1 := by decide
  rw [hpat]
  apply Nat.eq_of_testBit_eq; intro b
  have hjlt : j < NMAX_S + 1 := by unfold NMAX_S at hj ⊢; omega
  rw [slot_land, Nat.testBit_and, hv]
  simp only [hjlt, ↓reduceIte]
  rw [testBit_slot, nat_shr, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
    testBit_slot, Nat.testBit_two_pow_sub_one]
  by_cases hb : b < W_S - SH_S
  · have hadd : j * W_S + b + SH_S = j * W_S + (b + SH_S) := by omega
    have hb1 : b < W_S := by unfold W_S SH_S at hb; unfold W_S; omega
    have hb2 : b + SH_S < W_S := by unfold W_S SH_S at hb; unfold W_S SH_S; omega
    simp [hb, hb1, hb2, hadd]
  · have hb2 : ¬ (b + SH_S < W_S) := by unfold W_S SH_S at hb; unfold W_S SH_S; omega
    simp [hb, hb2]

private lemma shrWS_lt (x : ℕ) : shrWS x vMask_S < 2 ^ ((NMAX_S + 1) * W_S) := by
  unfold shrWS vMask_S
  have hpat : Nat.sub (Nat.shiftLeft 1 (Nat.sub W_S SH_S)) 1 = 2 ^ (W_S - SH_S) - 1 := by decide
  rw [hpat]
  have hvm : repMask (2 ^ (W_S - SH_S) - 1) W_S FUEL_S (NMAX_S + 1) < 2 ^ ((NMAX_S + 1) * W_S) :=
    repMask_lt (by decide) (by decide)
  apply lt_two_pow_of_testBit_eq_false; intro i hi
  rw [nat_land, Nat.testBit_and, testBit_eq_false_of_lt_two_pow hvm hi, Bool.and_false]

private lemma sum_range_split_pow {w len h : ℕ} (hh : h ≤ len) (f : ℕ → ℕ) :
    (∑ i ∈ range h, f i * 2 ^ (i * w)) +
      (∑ i ∈ range (len - h), f (h + i) * 2 ^ (i * w)) * 2 ^ (h * w) =
    ∑ i ∈ range len, f i * 2 ^ (i * w) := by
  have hsp : range len = range h ∪ Ico h len := by ext i; simp; omega
  have hdj : Disjoint (range h) (Ico h len) :=
    disjoint_left.2 fun i h1 h2 => by simp at h1 h2; omega
  rw [hsp, sum_union hdj]; congr 1; rw [sum_mul]
  refine sum_bij (fun i _ => h + i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
  · intro _ _ _ _ he; omega
  · intro i hi; simp only [mem_Ico] at hi; exact ⟨i - h, mem_range.2 (by omega), by omega⟩
  · intro i _; rw [mul_assoc, ← pow_add, ← add_mul, add_comm i h]

private lemma packTree_eq_sum (w : ℕ) (f : ℕ → ℕ) (lo fuel len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    packTree w f lo (fuel + 1) len = ∑ i ∈ range len, f (lo + i) * 2 ^ (i * w) := by
  induction fuel generalizing lo len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases this with rfl | rfl <;> simp [packTree]
  | succ k ih =>
    match len with
    | 0 => simp [packTree]
    | 1 => simp [packTree]
    | n + 2 =>
      unfold packTree; simp only [nat_add', nat_sub', nat_mul', nat_shl, nat_shr, pow_one]
      have hh : (n + 2) / 2 ≤ 2 ^ k := by rw [pow_succ'] at hlen; omega
      have hr : n + 2 - (n + 2) / 2 ≤ 2 ^ k := by rw [pow_succ'] at hlen; omega
      rw [ih lo _ hh, ih (lo + (n + 2) / 2) _ hr]
      have heq := sum_range_split_pow (w := w) (show (n + 2) / 2 ≤ n + 2 by omega) (fun i => f (lo + i))
      simpa only [add_assoc] using heq

private lemma spreadNat_eq_sum (gw step g fuel len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    spreadNat gw step g (fuel + 1) len = ∑ i ∈ range len, slot gw g i * 2 ^ (i * step) := by
  induction fuel generalizing g len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases this with rfl | rfl <;> simp [spreadNat, lowBits_eq, slot]
  | succ k ih =>
    match len with
    | 0 => simp [spreadNat]
    | 1 => simp [spreadNat, lowBits_eq, slot]
    | n + 2 =>
      unfold spreadNat
      simp only [nat_add', nat_sub', nat_mul', nat_shl, nat_shr, pow_one]
      set h := (n + 2) / 2
      rw [ih _ h (by rw [pow_succ'] at hlen; omega),
        ih _ (n + 2 - h) (by rw [pow_succ'] at hlen; omega)]
      have hL : ∑ i ∈ range h, slot gw (lowBits g (h * gw)) i * 2 ^ (i * step) =
          ∑ i ∈ range h, slot gw g i * 2 ^ (i * step) :=
        sum_congr rfl fun i hi => by
          have hi' := mem_range.1 hi; simp only [slot_lowBits_mul, hi', ↓reduceIte]
      have hR : ∑ i ∈ range (n + 2 - h), slot gw (g / 2 ^ (h * gw)) i * 2 ^ (i * step) =
          ∑ i ∈ range (n + 2 - h), slot gw g (h + i) * 2 ^ (i * step) :=
        sum_congr rfl fun i _ => by
          have := slot_shift_mul gw g h i; rw [nat_shr] at this; rw [this, add_comm]
      rw [hL, hR]
      exact sum_range_split_pow (show h ≤ n + 2 by omega) (fun i => slot gw g i)

private lemma buildGTree_eq_sum (q lo h1 h2 h3 fuel len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    buildGTree q lo h1 h2 h3 (fuel + 1) len =
      ∑ i ∈ range len, gCell q (lo + i) (slot HW_S h1 i) (slot HW_S h2 i) (slot HW_S h3 i) *
        2 ^ (i * HW_S) := by
  induction fuel generalizing lo h1 h2 h3 len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases this with rfl | rfl <;> simp [buildGTree, lowBits_eq, slot]
  | succ k ih =>
    match len with
    | 0 => simp [buildGTree]
    | 1 => simp [buildGTree, lowBits_eq, slot]
    | n + 2 =>
      unfold buildGTree
      simp only [nat_add', nat_sub', nat_mul', nat_shl, nat_shr, pow_one]
      set h := (n + 2) / 2
      rw [ih lo _ _ _ h (by rw [pow_succ'] at hlen; omega),
        ih (lo + h) _ _ _ (n + 2 - h) (by rw [pow_succ'] at hlen; omega)]
      have hL : ∑ i ∈ range h, gCell q (lo + i)
            (slot HW_S (lowBits h1 (h * HW_S)) i) (slot HW_S (lowBits h2 (h * HW_S)) i)
            (slot HW_S (lowBits h3 (h * HW_S)) i) * 2 ^ (i * HW_S) =
          ∑ i ∈ range h, gCell q (lo + i) (slot HW_S h1 i) (slot HW_S h2 i) (slot HW_S h3 i) *
            2 ^ (i * HW_S) :=
        sum_congr rfl fun i hi => by
          have hi' := mem_range.1 hi
          simp only [slot_lowBits_mul, hi', ↓reduceIte]
      have hR : ∑ i ∈ range (n + 2 - h), gCell q (lo + h + i)
            (slot HW_S (h1 / 2 ^ (h * HW_S)) i) (slot HW_S (h2 / 2 ^ (h * HW_S)) i)
            (slot HW_S (h3 / 2 ^ (h * HW_S)) i) * 2 ^ (i * HW_S) =
          ∑ i ∈ range (n + 2 - h), gCell q (lo + (h + i))
            (slot HW_S h1 (h + i)) (slot HW_S h2 (h + i)) (slot HW_S h3 (h + i)) *
            2 ^ (i * HW_S) :=
        sum_congr rfl fun i _ => by
          have s1 := slot_shift_mul HW_S h1 h i; have s2 := slot_shift_mul HW_S h2 h i
          have s3 := slot_shift_mul HW_S h3 h i; simp only [nat_shr] at s1 s2 s3
          rw [s1, s2, s3, add_comm i h, add_assoc]
      rw [hL, hR]
      exact sum_range_split_pow (show h ≤ n + 2 by omega)
        (fun i => gCell q (lo + i) (slot HW_S h1 i) (slot HW_S h2 i) (slot HW_S h3 i))

private lemma phiLoop_le (n res d fuel : ℕ) : phiLoop n res d fuel ≤ res := by
  induction fuel generalizing n res d with
  | zero => exact le_rfl
  | succ k ih =>
    unfold phiLoop; split <;> split
    · exact Nat.sub_le _ _
    · exact le_rfl
    · exact le_trans (ih _ _ _) (Nat.sub_le _ _)
    · exact ih _ _ _

private lemma phiFast_le (n : ℕ) : phiFast n ≤ n := by
  unfold phiFast; split
  · exact Nat.zero_le _
  · split
    · exact le_trans (phiLoop_le _ _ _ _) (by rw [nat_shr]; exact Nat.div_le_self _ _)
    · exact phiLoop_le _ _ _ _

private lemma phiSumTree_eq_sum (lo fuel len : ℕ) (hlo : 1 ≤ lo) (hlen : len ≤ 2 ^ fuel) :
    phiSumTree lo (fuel + 1) len =
      ∑ h ∈ Ico lo (lo + len),
        ∑ m ∈ Icc 1 (MMAX_S / h), phiFast h * 2 ^ (h * m * PW_S) := by
  induction fuel generalizing lo len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases this with rfl | rfl
    · simp [phiSumTree]
    · unfold phiSumTree; simp only [nat_mul', nat_div', nat_shl]
      have hcnt : MMAX_S / lo < 2 ^ FUEL_S :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
      rw [repMask_eq_sum _ _ _ _ hcnt, Nat.Ico_succ_singleton, sum_singleton, sum_mul]
      refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
      · intro _ _ _ _ he; omega
      · intro m hm; simp only [mem_Icc] at hm; exact ⟨m - 1, mem_range.2 (by omega), by omega⟩
      · intro i _; rw [mul_assoc, ← pow_add]; congr 2; ring
  | succ k ih =>
    match len with
    | 0 => simp [phiSumTree]
    | 1 =>
      unfold phiSumTree; simp only [nat_mul', nat_div', nat_shl]
      have hcnt : MMAX_S / lo < 2 ^ FUEL_S :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
      rw [repMask_eq_sum _ _ _ _ hcnt, Nat.Ico_succ_singleton, sum_singleton, sum_mul]
      refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
      · intro _ _ _ _ he; omega
      · intro m hm; simp only [mem_Icc] at hm; exact ⟨m - 1, mem_range.2 (by omega), by omega⟩
      · intro i _; rw [mul_assoc, ← pow_add]; congr 2; ring
    | n + 2 =>
      unfold phiSumTree; simp only [nat_add', nat_sub', nat_shr, pow_one]
      set h := (n + 2) / 2
      rw [ih lo h hlo (by rw [pow_succ'] at hlen; omega),
        ih (lo + h) (n + 2 - h) (by omega) (by rw [pow_succ'] at hlen; omega)]
      rw [show lo + h + (n + 2 - h) = lo + (n + 2) by omega,
        ← sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
      congr 1; ext x; simp; omega

section PhiTotient
set_option linter.constructorNameAsVariable false
private lemma phiFast_eq_totient {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ MMAX_S) :
    phiFast n = n.totient := by
  have heq : phiSumTree 1 FUEL_S MMAX_S = packTree PW_S id 0 FUEL_S (MMAX_S + 1) :=
    Nat.eq_of_beq_eq_true checkPhiCert_true
  have hF : FUEL_S = 11 + 1 := rfl
  have hLHS : phiSumTree 1 FUEL_S MMAX_S =
      ∑ k ∈ range (MMAX_S + 1), (∑ h ∈ k.divisors, phiFast h) * 2 ^ (k * PW_S) := by
    rw [hF, phiSumTree_eq_sum 1 11 MMAX_S (by omega) (by decide), sum_sigma']
    simp_rw [sum_mul]; rw [sum_sigma']
    refine sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Ico, mem_Icc, mem_range, Nat.mem_divisors] at hp ⊢
      have hmul : p.2 * p.1 ≤ MMAX_S := (Nat.le_div_iff_mul_le (by omega)).1 hp.2.2
      rw [Nat.mul_comm] at hmul
      exact ⟨by omega, dvd_mul_right _ _, by nlinarith⟩
    · intro p₁ hp₁ p₂ hp₂ he
      simp only [mem_sigma, mem_Ico, mem_Icc] at hp₁ hp₂
      have hf : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd he
      have hm : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg Sigma.fst he
      rw [hf] at hm
      exact Sigma.ext hf (heq_of_eq (Nat.eq_of_mul_eq_mul_left (by omega) hm))
    · intro q hq
      simp only [mem_sigma, mem_range, Nat.mem_divisors] at hq
      have hqpos : 0 < q.1 := Nat.pos_of_ne_zero hq.2.2
      have hdpos : 0 < q.2 := Nat.pos_of_dvd_of_pos hq.2.1 hqpos
      have hdle : q.2 ≤ q.1 := Nat.le_of_dvd hqpos hq.2.1
      refine ⟨⟨q.2, q.1 / q.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico, mem_Icc]
        exact ⟨⟨hdpos, by omega⟩, Nat.div_pos hdle hdpos, Nat.div_le_div_right (by omega)⟩
      · exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)
    · intro _ _; rfl
  have hnc : ∀ k < MMAX_S + 1, ∑ h ∈ k.divisors, phiFast h < 2 ^ PW_S := fun k hk => by
    calc ∑ h ∈ k.divisors, phiFast h
        ≤ ∑ h ∈ k.divisors, h := sum_le_sum fun h _ => phiFast_le h
      _ ≤ ∑ h ∈ Icc 1 MMAX_S, h := sum_le_sum_of_subset_of_nonneg (fun h hh => by
          rw [Nat.mem_divisors] at hh; rw [mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos hh.1 (Nat.pos_of_ne_zero hh.2),
            le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2) hh.1) (by omega)⟩) fun _ _ _ => Nat.zero_le _
      _ ≤ MMAX_S * MMAX_S := le_trans (sum_le_sum fun h hh => (mem_Icc.1 hh).2) (by
          rw [sum_const, smul_eq_mul, Nat.card_Icc]; exact Nat.mul_le_mul_right _ (by omega))
      _ < 2 ^ PW_S := by decide
  have hsum_eq : ∀ k ≤ MMAX_S, ∑ h ∈ k.divisors, phiFast h = k := fun k hk => by
    have hs := congrArg (fun x => slot PW_S x k) heq
    rw [hLHS, hF, packTree_eq_sum PW_S id 0 11 (MMAX_S + 1) (by decide),
      slot_sum PW_S (MMAX_S + 1) _ hnc k] at hs
    simp only [id, zero_add] at hs
    rw [slot_sum PW_S (MMAX_S + 1) _ (fun i hi => lt_of_lt_of_le hi (by decide)) k] at hs
    simpa [hk, show k < MMAX_S + 1 by omega] using hs
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    have h1s := hsum_eq m hn
    have h2s := Nat.sum_totient m
    have hmem : m ∈ m.divisors := Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem] at h1s h2s
    have her : ∑ h ∈ m.divisors.erase m, phiFast h = ∑ h ∈ m.divisors.erase m, h.totient :=
      sum_congr rfl fun h hh => by
        have hne := (Finset.mem_erase.1 hh).1
        have hd := Nat.mem_divisors.1 (Finset.mem_erase.1 hh).2
        have hle := Nat.le_of_dvd (by omega) hd.1
        exact ih h (by omega) (Nat.pos_of_dvd_of_pos hd.1 (by omega)) (by omega)
    omega
end PhiTotient

private lemma sumKTree_one (g lo k : ℕ) (gf : ℕ → ℕ)
    (hg : ∀ i < NMAX_S / lo - 1, slot HW_S g i = gf i) :
    sumKTree g lo (k + 1) 1 =
      ∑ m ∈ Icc 2 (NMAX_S / lo),
        ((phiFast lo * ONE_S) / (lo * lo)) * gf (m - 2) * 2 ^ (lo * m * W_S) := by
  unfold sumKTree; simp only [nat_div', nat_sub', nat_mul']
  cases hcnt : NMAX_S / lo - 1 with
  | zero =>
    simp only [show Icc 2 (NMAX_S / lo) = ∅ by ext m; simp; omega, sum_empty]
  | succ c =>
    simp only [nat_shl, pow_one]
    have hc_le : c + 1 ≤ 2 ^ 11 := by
      have hdl : NMAX_S / lo ≤ NMAX_S := Nat.div_le_self _ _
      have hnm : NMAX_S = 1819 := rfl; omega
    rw [show FUEL_S = 11 + 1 from rfl,
      spreadNat_eq_sum HW_S (lo * W_S) _ 11 (c + 1) hc_le, mul_sum, sum_mul]
    refine sum_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
    · intro _ _ _ _ he; omega
    · intro m hm; simp only [mem_Icc] at hm; exact ⟨m - 2, mem_range.2 (by omega), by omega⟩
    · intro i hi
      have hi' := mem_range.1 hi
      simp only [slot_lowBits_mul, hi', ↓reduceIte]
      rw [hg i (by omega), show i + 2 - 2 = i by omega]
      calc (phiFast lo * ONE_S / (lo * lo)) * (gf i * 2 ^ (i * (lo * W_S))) * 2 ^ (lo * W_S * 2)
          = (phiFast lo * ONE_S / (lo * lo)) * gf i *
              (2 ^ (i * (lo * W_S)) * 2 ^ (lo * W_S * 2)) := by ring
        _ = (phiFast lo * ONE_S / (lo * lo)) * gf i * 2 ^ (lo * (i + 2) * W_S) := by
            rw [← pow_add]; congr 2; ring

private lemma sumKTree_eq_sum (g lo fuel len : ℕ) (gf : ℕ → ℕ)
    (hlo : 1 ≤ lo) (hlen : len ≤ 2 ^ fuel)
    (hg : ∀ i < NMAX_S / lo - 1, slot HW_S g i = gf i) :
    sumKTree g lo (fuel + 1) len =
      ∑ h ∈ Ico lo (lo + len),
        ∑ m ∈ Icc 2 (NMAX_S / h),
          ((phiFast h * ONE_S) / (h * h)) * gf (m - 2) * 2 ^ (h * m * W_S) := by
  induction fuel generalizing g lo len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases this with rfl | rfl
    · simp [sumKTree]
    · rw [Nat.Ico_succ_singleton, sum_singleton]; exact sumKTree_one g lo 0 gf hg
  | succ k ih =>
    match len with
    | 0 => simp [sumKTree]
    | 1 => rw [Nat.Ico_succ_singleton, sum_singleton]; exact sumKTree_one g lo (k + 1) gf hg
    | n + 2 =>
      unfold sumKTree
      simp only [nat_add', nat_sub', nat_mul', nat_div', nat_shr, pow_one]
      set h := (n + 2) / 2
      have hdiv_le : NMAX_S / (lo + h) ≤ NMAX_S / lo :=
        Nat.div_le_div_left (by omega) hlo
      rw [ih g lo h hlo (by rw [pow_succ'] at hlen; omega) hg,
        ih _ (lo + h) (n + 2 - h) (by omega) (by rw [pow_succ'] at hlen; omega) (fun i hi => by
          simp only [slot_lowBits_mul, hi, ↓reduceIte]; exact hg i (by omega))]
      rw [show lo + h + (n + 2 - h) = lo + (n + 2) by omega,
        ← sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
      congr 1; ext x; simp; omega

private lemma checkSignTree_sound (lo k1 k2 c1 p2 p3 s2 ck ks fuel len : ℕ)
    (hlen : len ≤ 2 ^ fuel)
    (h : checkSignTree lo k1 k2 c1 p2 p3 s2 ck ks (fuel + 1) len = true) :
    ∀ i < len,
      checkRow (lo + i) (slot W_S k1 i) (slot W_S k2 i) (slot W_S c1 i)
        (slot W_S p2 i) (slot W_S p3 i) (slot W_S s2 i)
        (slot W_S ck i) (slot W_S ks i) = true := by
  induction fuel generalizing lo k1 k2 c1 p2 p3 s2 ck ks len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases this with rfl | rfl
    · intro i hi; omega
    · intro i hi; obtain rfl : i = 0 := by omega
      unfold checkSignTree at h
      simpa only [add_zero, lowBits_eq, slot, zero_mul, pow_zero, Nat.div_one] using h
  | succ k ih =>
    match len with
    | 0 => intro i hi; omega
    | 1 =>
      intro i hi; obtain rfl : i = 0 := by omega
      unfold checkSignTree at h
      simpa only [add_zero, lowBits_eq, slot, zero_mul, pow_zero, Nat.div_one] using h
    | n + 2 =>
      unfold checkSignTree at h
      simp only [nat_add', nat_sub', nat_mul', nat_shr, pow_one, Bool.and_eq_true] at h
      set m := (n + 2) / 2
      intro i hi
      by_cases him : i < m
      · have hr := ih lo _ _ _ _ _ _ _ _ m (by rw [pow_succ'] at hlen; omega) h.1 i him
        simpa only [slot_lowBits_mul, him, ↓reduceIte] using hr
      · have hr := ih (lo + m) _ _ _ _ _ _ _ _ (n + 2 - m)
          (by rw [pow_succ'] at hlen; omega) h.2 (i - m) (by omega)
        have rs : ∀ x, slot W_S (x / 2 ^ (m * W_S)) (i - m) = slot W_S x i := fun x => by
          have := slot_shift_mul W_S x m (i - m); rw [nat_shr] at this
          rw [this, show i - m + m = i by omega]
        simpa only [rs, show lo + m + (i - m) = lo + i by omega] using hr

/-! ### 5. Exact Rational Enclosure Chain & Small-`d` Classification -/

private lemma nat_div_bounds_q (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) ∧ (a : ℚ) / (b : ℚ) ≤ ((a / b : ℕ) : ℚ) + 1 := by
  have hbp : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.2 hb
  have hdm : ((a / b : ℕ) : ℚ) * (b : ℚ) + ((a % b : ℕ) : ℚ) = (a : ℚ) := by
    have h := Nat.div_add_mod a b; rw [Nat.mul_comm] at h; exact_mod_cast h
  have hml : ((a % b : ℕ) : ℚ) < (b : ℚ) := by exact_mod_cast Nat.mod_lt a hb
  have hmn : (0 : ℚ) ≤ ((a % b : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hbp, div_le_iff₀ hbp]
  constructor <;> nlinarith only [hdm, hml, hmn]

private lemma mulFlS_bounds_q (a b : ℕ) :
    ((mulFlS a b : ℕ) : ℚ) ≤ (a : ℚ) * (b : ℚ) / (ONE_S : ℚ) ∧
    (a : ℚ) * (b : ℚ) / (ONE_S : ℚ) ≤ ((mulFlS a b : ℕ) : ℚ) + 1 := by
  have heq : mulFlS a b = (a * b) / ONE_S := by
    unfold mulFlS; rw [nat_shr, nat_mul', one_s_eq]
  rw [heq]; simpa only [Nat.cast_mul] using nat_div_bounds_q (a * b) one_s_pos

private lemma nat_sub_ge_q (a b : ℕ) : (a : ℚ) - (b : ℚ) ≤ ((a - b : ℕ) : ℚ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.2 h; linarith only [this]

private lemma nat_sub_le_q {a b : ℕ} {x : ℚ} (hx : 0 ≤ x) (h : (a : ℚ) - (b : ℚ) ≤ x) :
    ((a - b : ℕ) : ℚ) ≤ x := by
  rcases le_total b a with hba | hba
  · rwa [Nat.cast_sub hba]
  · rwa [Nat.sub_eq_zero_of_le hba, Nat.cast_zero]

private lemma harm_bounds_1819 {m : ℕ} (hm : m ≤ NMAX_S) :
    harm 1 m ≤ 9 ∧ harm 2 m ≤ 2 ∧ harm 3 m ≤ 2 := by
  have h1 : (harm 1 m : ℝ) ≤ 9 := by
    rcases eq_or_ne m 0 with rfl | h0
    · simp [harm_zero]
    · have hle := le_trans (show (harm 1 m : ℝ) ≤ (harm 1 (m + 1) : ℝ) by
        exact_mod_cast harm_mono 1 (Nat.le_succ m)) (harm_one_le_one_add_log (Nat.pos_of_ne_zero h0))
      have hm2048 : (m : ℝ) ≤ (2 : ℝ) ^ 11 := by
        have : m ≤ 2048 := by have : NMAX_S = 1819 := rfl; omega
        exact_mod_cast this
      have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) hm2048
      rw [Real.log_pow] at hlog; push_cast at hlog
      linarith only [hle, hlog, Real.log_two_lt_d9]
  have h2 : (harm 2 m : ℝ) ≤ 2 := by
    unfold harm; push_cast
    exact le_trans (sum_le_sum_of_subset_of_nonneg (fun r hr => by
      simp only [mem_Ico, mem_Icc] at hr ⊢; omega) fun _ _ _ => by positivity) (sum_inv_sq_le_two m)
  have h3 : harm 3 m ≤ harm 2 m := by
    unfold harm; apply sum_le_sum; intro r hr
    have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (mem_Ico.1 hr).1
    exact inv_anti₀ (pow_pos (by linarith only [hr1]) 2) (pow_le_pow_right₀ hr1 (by decide))
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, le_trans h3 (by exact_mod_cast h2)⟩

private lemma le_div_add_of_mul_le {a b c d : ℚ} (hd : 0 < d) (h : d * a ≤ b + c * d) :
    a ≤ b / d + c := by
  rw [← mul_le_mul_iff_right₀ hd, mul_add, mul_div_cancel₀ _ hd.ne']; linarith only [h]

private lemma div_le_mmax {k h : ℕ} (hk : k ≤ NMAX_S) (hd : h ∣ k) (h2 : 2 ≤ k / h) :
    h ≤ MMAX_S := by
  have hmul : 2 * h ≤ k := by
    calc 2 * h = h * 2 := Nat.mul_comm 2 h
      _ ≤ h * (k / h) := Nat.mul_le_mul_left h h2
      _ = k := Nat.mul_div_cancel' hd
  have hnm : NMAX_S = 1819 := rfl; have hmm : MMAX_S = 909 := rfl; omega

private lemma hL_spec_gen (p : ℕ)
    (invF : ℕ → ℕ) (hinv : ∀ r, invF r = ONE_S / r ^ p)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ NMAX_S) :
    let hL := lowBits (Nat.mul (packTree HW_S invF 1 FUEL_S NM_S) onesH_S) (NM_S * HW_S)
    ((slot HW_S hL (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * harm p m ∧
    (ONE_S : ℚ) * harm p m ≤ ((slot HW_S hL (m - 2) : ℕ) : ℚ) + (EH_S : ℚ) := by
  intro hL
  have hpt : packTree HW_S invF 1 FUEL_S NM_S = ∑ i ∈ range NM_S, invF (1 + i) * 2 ^ (i * HW_S) :=
    packTree_eq_sum HW_S invF 1 11 NM_S (by decide)
  have hinv_lt : ∀ i < NM_S, invF (1 + i) < 2 ^ HW_S := fun i _ => by
    rw [hinv]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hpx_lt : packTree HW_S invF 1 FUEL_S NM_S < 2 ^ (NM_S * HW_S) := by
    rw [hpt]; exact sum_slots_lt HW_S NM_S _ hinv_lt
  have ho_lt : onesH_S < 2 ^ (NM_S * HW_S) := repMask_lt (by decide) (by decide)
  have ho_sl : ∀ j < NM_S, slot HW_S onesH_S j = 1 := fun j hj => by
    unfold onesH_S; rw [slot_repMask (by decide) (by decide)]; simp only [hj, ↓reduceIte]
  have hnc : ∀ k < NM_S,
      (∑ i ∈ range (k + 1), slot HW_S (packTree HW_S invF 1 FUEL_S NM_S) i *
        slot HW_S onesH_S (k - i)) < 2 ^ HW_S := fun k hk => by
    calc _ ≤ ∑ _i ∈ range (k + 1), ONE_S := sum_le_sum fun i hi => by
          have hi' : i < NM_S := by have := mem_range.1 hi; omega
          rw [hpt, slot_sum HW_S NM_S _ hinv_lt i, ho_sl (k - i) (by omega), mul_one]
          simp only [hi', ↓reduceIte, hinv]; exact Nat.div_le_self _ _
      _ = (k + 1) * ONE_S := by rw [sum_const, smul_eq_mul, card_range]
      _ ≤ NM_S * ONE_S := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ HW_S := by decide
  have hm_lt : m - 2 < NM_S := by have : NMAX_S = 1819 := rfl; have : NM_S = 1818 := rfl; omega
  have hsl : slot HW_S hL (m - 2) = ∑ r ∈ Ico 1 m, ONE_S / r ^ p := by
    dsimp only [hL]; rw [slot_lowBits_mul]; simp only [hm_lt, ↓reduceIte]
    rw [nat_mul', slot_mul_poly (by decide : 0 < HW_S) hpx_lt ho_lt hnc hm_lt]
    refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
    · intro _ _ _ _ he; omega
    · intro r hr; simp only [mem_Ico] at hr; exact ⟨r - 1, mem_range.2 (by omega), by omega⟩
    · intro i hi
      have hi' : i < NM_S := by have := mem_range.1 hi; omega
      rw [hpt, slot_sum HW_S NM_S _ hinv_lt i, ho_sl (m - 2 - i) (by omega), mul_one]
      simp only [hi', ↓reduceIte, hinv, add_comm 1 i]
  rw [hsl]; unfold harm; rw [mul_sum]; push_cast
  constructor
  · apply sum_le_sum; intro r hr
    have hrp : 0 < r ^ p := pow_pos (mem_Ico.1 hr).1 p
    have hb := (nat_div_bounds_q ONE_S hrp).1
    push_cast at hb; rwa [div_eq_mul_inv] at hb
  · have hstep : ∑ r ∈ Ico 1 m, (ONE_S : ℚ) * ((r : ℚ) ^ p)⁻¹ ≤
        ∑ r ∈ Ico 1 m, (((ONE_S / r ^ p : ℕ) : ℚ) + 1) := sum_le_sum fun r hr => by
      have hrp : 0 < r ^ p := pow_pos (mem_Ico.1 hr).1 p
      have hb := (nat_div_bounds_q ONE_S hrp).2
      push_cast at hb; rwa [div_eq_mul_inv] at hb
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at hstep
    have hcard : ((m - 1 : ℕ) : ℚ) ≤ (EH_S : ℚ) := by
      exact_mod_cast (show m - 1 ≤ EH_S by have : NMAX_S = 1819 := rfl; have : EH_S = 2000 := rfl; omega)
    linarith only [hstep, hcard]

private lemma h1L_spec {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ NMAX_S) :
    ((slot HW_S h1L_S (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * harm 1 m ∧
    (ONE_S : ℚ) * harm 1 m ≤ ((slot HW_S h1L_S (m - 2) : ℕ) : ℚ) + (EH_S : ℚ) :=
  hL_spec_gen 1 _ (fun r => by simp [nat_div']) hm2 hm

private lemma h2L_spec {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ NMAX_S) :
    ((slot HW_S h2L_S (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * harm 2 m ∧
    (ONE_S : ℚ) * harm 2 m ≤ ((slot HW_S h2L_S (m - 2) : ℕ) : ℚ) + (EH_S : ℚ) :=
  hL_spec_gen 2 _ (fun r => by rw [nat_div', nat_mul', sq]) hm2 hm

private lemma h3L_spec {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ NMAX_S) :
    ((slot HW_S h3L_S (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * harm 3 m ∧
    (ONE_S : ℚ) * harm 3 m ≤ ((slot HW_S h3L_S (m - 2) : ℕ) : ℚ) + (EH_S : ℚ) :=
  hL_spec_gen 3 _ (fun r => by rw [nat_div', nat_mul', nat_mul']; ring_nf) hm2 hm

private noncomputable def gValQ (q m : ℕ) : ℚ :=
  ((m : ℚ) ^ q / (m : ℚ) ^ 2) * elemSym q m

private lemma gValQ_nonneg (q m : ℕ) : 0 ≤ gValQ q m :=
  mul_nonneg (by positivity) (elemSym_nonneg q m)

private lemma g123_cell_specs {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ NMAX_S) :
    let a := slot HW_S h1L_S (m - 2)
    let b := slot HW_S h2L_S (m - 2)
    let c := slot HW_S h3L_S (m - 2)
    (gValQ 1 m ≤ 5 ∧ ((gCell 1 m a 0 0 : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 1 m ∧
      (ONE_S : ℚ) * gValQ 1 m ≤ ((gCell 1 m a 0 0 : ℕ) : ℚ) + (EG1_S : ℚ)) ∧
    (gValQ 2 m ≤ 41 ∧ ((gCell 2 m a b 0 : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 2 m ∧
      (ONE_S : ℚ) * gValQ 2 m ≤ ((gCell 2 m a b 0 : ℕ) : ℚ) + (EG2_S : ℚ)) ∧
    (gValQ 3 m ≤ 223000 ∧ ((gCell 3 m a b c : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 3 m ∧
      (ONE_S : ℚ) * gValQ 3 m ≤ ((gCell 3 m a b c : ℕ) : ℚ) + (EG3_S : ℚ)) := by
  intro a b c
  have hOp : (0 : ℚ) < (ONE_S : ℚ) := one_s_q_pos
  have hmp : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 (by omega)
  have hm2q : (2 : ℚ) ≤ (m : ℚ) := Nat.cast_le.2 hm2
  have hmNq : (m : ℚ) ≤ 1819 := by exact_mod_cast (show m ≤ 1819 by have : NMAX_S = 1819 := rfl; omega)
  obtain ⟨hH1u, hH2u, hH3u⟩ := harm_bounds_1819 hm
  have hH1nn : 0 ≤ harm 1 m := harm_nonneg 1 m
  have hH2nn : 0 ≤ harm 2 m := harm_nonneg 2 m
  have hH3nn : 0 ≤ harm 3 m := harm_nonneg 3 m
  obtain ⟨haL, haU⟩ := h1L_spec hm2 hm
  obtain ⟨hbL, hbU⟩ := h2L_spec hm2 hm
  obtain ⟨hcL, hcU⟩ := h3L_spec hm2 hm
  have ha_le : (a : ℚ) ≤ 9 * (ONE_S : ℚ) := le_trans haL (by nlinarith only [hH1u, hOp])
  have hb_le : (b : ℚ) ≤ 2 * (ONE_S : ℚ) := le_trans hbL (by nlinarith only [hH2u, hOp])
  have hEH : (EH_S : ℚ) = 2000 := by decide
  have hEH2 : (EH_S : ℚ) * (EH_S : ℚ) ≤ (ONE_S : ℚ) := by exact_mod_cast (by decide : EH_S * EH_S ≤ ONE_S)
  have h36EH : (36002 : ℚ) * (EH_S : ℚ) ≤ (ONE_S : ℚ) := by exact_mod_cast (by decide : 36002 * EH_S ≤ ONE_S)
  -- q = 1
  have hg1_eq : gValQ 1 m = harm 1 m / (m : ℚ) := by
    unfold gValQ; rw [elemSym_one]; field_simp [hmp.ne']
  have hg1_bd : gValQ 1 m ≤ 5 := by rw [hg1_eq, div_le_iff₀ hmp]; nlinarith only [hH1u, hm2q]
  have ⟨hd1L, hd1U⟩ := nat_div_bounds_q a (by omega : 0 < m)
  have hg1L : ((gCell 1 m a 0 0 : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 1 m := by
    change ((a / m : ℕ) : ℚ) ≤ _; rw [hg1_eq, mul_div_assoc']
    exact le_trans hd1L (div_le_div_of_nonneg_right haL hmp.le)
  have hg1U : (ONE_S : ℚ) * gValQ 1 m ≤ ((gCell 1 m a 0 0 : ℕ) : ℚ) + (EG1_S : ℚ) := by
    change _ ≤ ((a / m : ℕ) : ℚ) + _; rw [hg1_eq, mul_div_assoc']
    have h1 : (ONE_S : ℚ) * harm 1 m / (m : ℚ) ≤ ((a : ℚ) + (EH_S : ℚ)) / (m : ℚ) :=
      div_le_div_of_nonneg_right haU hmp.le
    have h2 : (EH_S : ℚ) / (m : ℚ) ≤ 1000 := by rw [div_le_iff₀ hmp, hEH]; linarith only [hm2q]
    have hE1 : (EG1_S : ℚ) = 1024 := by decide
    linarith only [hd1U, h1, h2, hE1, add_div (a : ℚ) (EH_S : ℚ) (m : ℚ)]
  -- sq = mulFlS a a
  set sqA := mulFlS a a
  obtain ⟨hsqL, hsqU⟩ := mulFlS_bounds_q a a
  have hsq_le_H : (sqA : ℚ) ≤ (ONE_S : ℚ) * (harm 1 m) ^ 2 := by
    refine le_trans hsqL ?_; rw [div_le_iff₀ hOp]
    have hmul := mul_le_mul haL haL (Nat.cast_nonneg a) (mul_nonneg hOp.le hH1nn)
    linarith only [hmul]
  have hH_le_sq : (ONE_S : ℚ) * (harm 1 m) ^ 2 ≤ (sqA : ℚ) + 36002 := by
    have hsq1 : ((ONE_S : ℚ) * harm 1 m) ^ 2 ≤ ((a : ℚ) + (EH_S : ℚ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hOp.le hH1nn) haU 2
    have hnum : (ONE_S : ℚ) * ((ONE_S : ℚ) * (harm 1 m) ^ 2) ≤
        (a : ℚ) * (a : ℚ) + 36001 * (ONE_S : ℚ) := by
      have : 2 * (a : ℚ) * (EH_S : ℚ) ≤ 36000 * (ONE_S : ℚ) := by rw [hEH]; linarith only [ha_le]
      linarith only [hsq1, this, hEH2]
    have hdiv := le_div_add_of_mul_le hOp hnum
    linarith only [hdiv, hsqU]
  -- q = 2
  have hg2_eq : gValQ 2 m = ((harm 1 m) ^ 2 - harm 2 m) / 2 := by
    unfold gValQ; rw [elemSym_two, div_self (pow_ne_zero 2 hmp.ne'), one_mul]
  have hg2_bd : gValQ 2 m ≤ 41 := by rw [hg2_eq]; nlinarith only [hH1u, hH1nn, hH2nn]
  have hg2_c : gCell 2 m a b 0 = (sqA - (b + EH_S)) / 2 := by
    unfold gCell; simp only [nat_shr, nat_sub', nat_add', pow_one]; rfl
  obtain ⟨hd2L, hd2U⟩ := nat_div_bounds_q (sqA - (b + EH_S)) (by decide : 0 < 2)
  have hg2L : ((gCell 2 m a b 0 : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 2 m := by
    rw [hg2_c, hg2_eq]
    have hsub : ((sqA - (b + EH_S) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * ((harm 1 m) ^ 2 - harm 2 m) :=
      nat_sub_le_q (mul_nonneg hOp.le (by have := elemSym_nonneg 2 m; rw [elemSym_two] at this; linarith only [this]))
        (by push_cast; linarith only [hsq_le_H, hbU])
    linarith only [hd2L, hsub]
  have hg2U : (ONE_S : ℚ) * gValQ 2 m ≤ ((gCell 2 m a b 0 : ℕ) : ℚ) + (EG2_S : ℚ) := by
    rw [hg2_c, hg2_eq]
    have hsg := nat_sub_ge_q sqA (b + EH_S); push_cast at hsg
    have hE2 : (EG2_S : ℚ) = 20000 := by decide
    linarith only [hd2U, hsg, hH_le_sq, hbL, hEH, hE2]
  -- q = 3
  have hg3_eq : gValQ 3 m = (m : ℚ) * (((harm 1 m) ^ 3 - 3 * harm 1 m * harm 2 m + 2 * harm 3 m) / 6) := by
    unfold gValQ; rw [elemSym_three, show (m : ℚ) ^ 3 / (m : ℚ) ^ 2 = (m : ℚ) by field_simp [hmp.ne']]
  have hg3_bd : gValQ 3 m ≤ 223000 := by
    rw [hg3_eq]
    have hcu : (harm 1 m) ^ 3 ≤ 729 := by
      have := pow_le_pow_left₀ hH1nn hH1u 3; norm_num at this; exact this
    have hcr : 0 ≤ harm 1 m * harm 2 m := mul_nonneg hH1nn hH2nn
    have hbr : ((harm 1 m) ^ 3 - 3 * harm 1 m * harm 2 m + 2 * harm 3 m) / 6 ≤ 733 / 6 := by
      linarith only [hcu, hcr, hH3u]
    nlinarith only [hmNq, hmp, hbr]
  set cuA := mulFlS sqA a
  set abA := mulFlS a b
  obtain ⟨hcuL, hcuU⟩ := mulFlS_bounds_q sqA a
  obtain ⟨habL, habU⟩ := mulFlS_bounds_q a b
  have hsq_le_81 : (sqA : ℚ) ≤ 81 * (ONE_S : ℚ) := by
    have h81 : (harm 1 m) ^ 2 ≤ 81 := by nlinarith only [hH1u, hH1nn]
    exact le_trans hsq_le_H (by nlinarith only [h81, hOp])
  have hcu_le_H : (cuA : ℚ) ≤ (ONE_S : ℚ) * (harm 1 m) ^ 3 := by
    refine le_trans hcuL ?_; rw [div_le_iff₀ hOp]
    have hmul := mul_le_mul hsq_le_H haL (Nat.cast_nonneg a) (mul_nonneg hOp.le (sq_nonneg _))
    exact le_trans hmul (le_of_eq (by ring))
  have hH_le_cu : (ONE_S : ℚ) * (harm 1 m) ^ 3 ≤ (cuA : ℚ) + 486020 := by
    have hm1 := mul_le_mul hH_le_sq haU (mul_nonneg hOp.le hH1nn) (by positivity)
    have hnum : (ONE_S : ℚ) * ((ONE_S : ℚ) * (harm 1 m) ^ 3) ≤
        (sqA : ℚ) * (a : ℚ) + 486019 * (ONE_S : ℚ) := by
      have t1 : (sqA : ℚ) * (EH_S : ℚ) ≤ 162000 * (ONE_S : ℚ) := by rw [hEH]; linarith only [hsq_le_81]
      have t2 : 36002 * (a : ℚ) ≤ 324018 * (ONE_S : ℚ) := by linarith only [ha_le]
      linarith only [hm1, t1, t2, h36EH]
    have hdiv := le_div_add_of_mul_le hOp hnum
    linarith only [hdiv, hcuU]
  have hab_le_H : (abA : ℚ) ≤ (ONE_S : ℚ) * (harm 1 m * harm 2 m) := by
    refine le_trans habL ?_; rw [div_le_iff₀ hOp]
    have hmul := mul_le_mul haL hbL (Nat.cast_nonneg b) (mul_nonneg hOp.le hH1nn)
    exact le_trans hmul (le_of_eq (by ring))
  have hH_le_ab : (ONE_S : ℚ) * (harm 1 m * harm 2 m) ≤ (abA : ℚ) + 22002 := by
    have hm1 := mul_le_mul haU hbU (mul_nonneg hOp.le hH2nn) (by positivity)
    have hnum : (ONE_S : ℚ) * ((ONE_S : ℚ) * (harm 1 m * harm 2 m)) ≤
        (a : ℚ) * (b : ℚ) + 22001 * (ONE_S : ℚ) := by
      have t1 : ((a : ℚ) + (b : ℚ)) * (EH_S : ℚ) ≤ 22000 * (ONE_S : ℚ) := by
        rw [hEH]; linarith only [ha_le, hb_le]
      linarith only [hm1, t1, hEH2]
    have hdiv := le_div_add_of_mul_le hOp hnum
    linarith only [hdiv, habU]
  have hg3_c : gCell 3 m a b c = m * ((cuA + 2 * c - 3 * (abA + 22002)) / 6) := by
    unfold gCell; simp only [nat_shl, nat_add', nat_mul', nat_sub', nat_div', pow_one, mul_comm c 2]; rfl
  obtain ⟨hd3L, hd3U⟩ := nat_div_bounds_q (cuA + 2 * c - 3 * (abA + 22002)) (by decide : 0 < 6)
  have hg3L : ((gCell 3 m a b c : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 3 m := by
    rw [hg3_c, hg3_eq, Nat.cast_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hmp.le
    have hsub : ((cuA + 2 * c - 3 * (abA + 22002) : ℕ) : ℚ) ≤
        (ONE_S : ℚ) * ((harm 1 m) ^ 3 - 3 * harm 1 m * harm 2 m + 2 * harm 3 m) :=
      nat_sub_le_q (mul_nonneg hOp.le (by have := elemSym_nonneg 3 m; rw [elemSym_three] at this; linarith only [this]))
        (by push_cast; linarith only [hcu_le_H, hcL, hH_le_ab])
    push_cast at hd3L; linarith only [hd3L, hsub]
  have hg3U : (ONE_S : ℚ) * gValQ 3 m ≤ ((gCell 3 m a b c : ℕ) : ℚ) + (EG3_S : ℚ) := by
    rw [hg3_c, hg3_eq, Nat.cast_mul, mul_left_comm]
    have hsg := nat_sub_ge_q (cuA + 2 * c) (3 * (abA + 22002)); push_cast at hsg hd3U
    have hinner : (ONE_S : ℚ) * (((harm 1 m) ^ 3 - 3 * harm 1 m * harm 2 m + 2 * harm 3 m) / 6) ≤
        (((cuA + 2 * c - 3 * (abA + 22002)) / 6 : ℕ) : ℚ) + 92672 := by
      linarith only [hd3U, hsg, hH_le_cu, hcU, hab_le_H, hEH]
    have hm_mul := mul_le_mul_of_nonneg_left hinner hmp.le
    have hE3 : (EG3_S : ℚ) = 200000000 := by decide
    nlinarith only [hm_mul, hmNq, hE3]
  exact ⟨⟨hg1_bd, hg1L, hg1U⟩, ⟨hg2_bd, hg2L, hg2U⟩, ⟨hg3_bd, hg3L, hg3U⟩⟩

private lemma slot_gL_eq (q : ℕ) (h1 h2 h3 : ℕ)
    (hb : ∀ m, 2 ≤ m → m ≤ NMAX_S →
      gCell q m (slot HW_S h1 (m - 2)) (slot HW_S h2 (m - 2)) (slot HW_S h3 (m - 2)) < 2 ^ HW_S)
    {i : ℕ} (hi : i < NM_S) :
    slot HW_S (buildGTree q 2 h1 h2 h3 FUEL_S NM_S) i =
      gCell q (2 + i) (slot HW_S h1 i) (slot HW_S h2 i) (slot HW_S h3 i) := by
  rw [show FUEL_S = 11 + 1 from rfl, buildGTree_eq_sum q 2 h1 h2 h3 11 NM_S (by decide),
    slot_sum HW_S NM_S _ (fun j hj => by
      have := hb (2 + j) (by omega) (by have : NMAX_S = 1819 := rfl; have : NM_S = 1818 := rfl; omega)
      simpa only [show 2 + j - 2 = j by omega] using this) i]
  simp only [hi, ↓reduceIte]

private lemma sum_totient_div_sq_le_nine :
    ∑ h ∈ Icc (1 : ℕ) MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2 ≤ 9 := by
  have h1 : ∑ h ∈ Icc (1 : ℕ) MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2 ≤ harm 1 (MMAX_S + 1) := by
    unfold harm
    rw [show Ico 1 (MMAX_S + 1) = Icc 1 MMAX_S by ext x; simp]
    apply sum_le_sum; intro h hh
    have hhp : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.2 (mem_Icc.1 hh).1
    have ht : (h.totient : ℚ) ≤ (h : ℚ) := Nat.cast_le.2 (Nat.totient_le h)
    rw [pow_one, div_le_iff₀ (pow_pos hhp 2), inv_mul_eq_div, le_div_iff₀ hhp]; nlinarith only [ht, hhp]
  exact le_trans h1 (harm_bounds_1819 (by decide)).1

section KSpec
set_option linter.constructorNameAsVariable false
private lemma kL_spec_gen (q gL Gmax EG EK : ℕ) (hq : 1 ≤ q)
    (hg_bd : ∀ m, 2 ≤ m → m ≤ NMAX_S → gValQ q m ≤ (Gmax : ℚ))
    (hg_enc : ∀ m, 2 ≤ m → m ≤ NMAX_S →
      ((slot HW_S gL (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ q m ∧
      (ONE_S : ℚ) * gValQ q m ≤ ((slot HW_S gL (m - 2) : ℕ) : ℚ) + (EG : ℚ))
    (hncG : 9 * Gmax < 2 ^ (W_S - 2 * SH_S))
    (hEK : 1 + 9 * EG + MMAX_S * Gmax ≤ EK)
    {n : ℕ} (hn : n ≤ NMAX_S) :
    ((slot W_S (shrWS (sumKTree gL 1 FUEL_S MMAX_S) vMask_S) n : ℕ) : ℚ) ≤
      (ONE_S : ℚ) * kCoeff q n ∧
    (ONE_S : ℚ) * kCoeff q n ≤
      ((slot W_S (shrWS (sumKTree gL 1 FUEL_S MMAX_S) vMask_S) n : ℕ) : ℚ) + (EK : ℚ) := by
  have hOp : (0 : ℚ) < (ONE_S : ℚ) := one_s_q_pos
  set wh : ℕ → ℕ := fun h => (phiFast h * ONE_S) / (h * h)
  set rawF : ℕ → ℕ := fun k =>
    ∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h), wh h * slot HW_S gL (k / h - 2)
  have hre : sumKTree gL 1 FUEL_S MMAX_S =
      ∑ k ∈ range (NMAX_S + 1), rawF k * 2 ^ (k * W_S) := by
    rw [show FUEL_S = 11 + 1 from rfl,
      sumKTree_eq_sum gL 1 11 MMAX_S (fun i => slot HW_S gL i) (by omega) (by decide) (fun _ _ => rfl),
      sum_sigma']
    simp_rw [rawF, sum_mul]; rw [sum_sigma']
    refine sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Ico, mem_Icc, mem_range, mem_filter, Nat.mem_divisors] at hp ⊢
      have hm : p.2 * p.1 ≤ NMAX_S := (Nat.le_div_iff_mul_le (by omega)).1 hp.2.2
      rw [Nat.mul_comm] at hm
      exact ⟨by omega, ⟨dvd_mul_right _ _, by nlinarith⟩, by rw [Nat.mul_div_cancel_left _ (by omega)]; omega⟩
    · intro p₁ hp₁ p₂ hp₂ he
      simp only [mem_sigma, mem_Ico, mem_Icc] at hp₁ hp₂
      have hf : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd he
      have hm : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg Sigma.fst he
      rw [hf] at hm
      exact Sigma.ext hf (heq_of_eq (Nat.eq_of_mul_eq_mul_left (by omega) hm))
    · intro r hr
      simp only [mem_sigma, mem_range, mem_filter, Nat.mem_divisors] at hr
      have hrp : 0 < r.1 := Nat.pos_of_ne_zero hr.2.1.2
      have hdp : 0 < r.2 := Nat.pos_of_dvd_of_pos hr.2.1.1 hrp
      have hmul : r.2 * (r.1 / r.2) = r.1 := Nat.mul_div_cancel' hr.2.1.1
      have hleM : r.2 ≤ MMAX_S := by
        have hnm : NMAX_S = 1819 := rfl; have hmm : MMAX_S = 909 := rfl; nlinarith
      refine ⟨⟨r.2, r.1 / r.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico, mem_Icc]
        exact ⟨⟨hdp, by omega⟩, hr.2.2, Nat.div_le_div_right (by omega)⟩
      · exact Sigma.ext hmul (heq_of_eq rfl)
    · intro p hp
      simp only [mem_sigma, mem_Ico] at hp
      dsimp only [wh]; rw [Nat.mul_div_cancel_left _ (by omega)]
  have hraw_le : ∀ k ≤ NMAX_S, ((rawF k : ℕ) : ℚ) ≤ (ONE_S : ℚ) ^ 2 * kCoeff q k ∧
      (ONE_S : ℚ) ^ 2 * kCoeff q k ≤
        ((rawF k : ℕ) : ℚ) + (ONE_S : ℚ) * (9 * (EG : ℚ) + (MMAX_S : ℚ) * (Gmax : ℚ)) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [rawF, Nat.divisors_zero, filter_empty, sum_empty, Nat.cast_zero, kCoeff_zero_n, mul_zero]
      exact ⟨le_rfl, by positivity⟩
    · rw [kCoeff_eq_h_sum hq (Nat.pos_of_ne_zero hk0), mul_sum]
      simp only [rawF, Nat.cast_sum, Nat.cast_mul]
      have hterm : ∀ h ∈ k.divisors.filter (fun h => 2 ≤ k / h),
          ((wh h : ℕ) : ℚ) * ((slot HW_S gL (k / h - 2) : ℕ) : ℚ) ≤
            (ONE_S : ℚ) ^ 2 * ((h.totient : ℚ) / (h : ℚ) ^ 2 * gValQ q (k / h)) ∧
          (ONE_S : ℚ) ^ 2 * ((h.totient : ℚ) / (h : ℚ) ^ 2 * gValQ q (k / h)) -
            ((wh h : ℕ) : ℚ) * ((slot HW_S gL (k / h - 2) : ℕ) : ℚ) ≤
            (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2 * (EG : ℚ) + (Gmax : ℚ)) := by
        intro h hh
        simp only [mem_filter, Nat.mem_divisors] at hh
        have hhp : 0 < h := Nat.pos_of_dvd_of_pos hh.1.1 (Nat.pos_of_ne_zero hk0)
        have hmul : h * (k / h) = k := Nat.mul_div_cancel' hh.1.1
        have hhM : h ≤ MMAX_S := div_le_mmax hk hh.1.1 hh.2
        have hmN : k / h ≤ NMAX_S := le_trans (Nat.div_le_self _ _) hk
        have hph : phiFast h = h.totient := phiFast_eq_totient hhp hhM
        obtain ⟨hwL, hwU⟩ := nat_div_bounds_q (phiFast h * ONE_S) (Nat.mul_pos hhp hhp)
        have hfrac : ((phiFast h * ONE_S : ℕ) : ℚ) / ((h * h : ℕ) : ℚ) =
            (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2) := by
          rw [hph, Nat.cast_mul, Nat.cast_mul]; ring
        have hwL' : ((wh h : ℕ) : ℚ) ≤ (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2) := by
          dsimp only [wh]; rwa [hfrac] at hwL
        have hwU' : (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2) ≤ ((wh h : ℕ) : ℚ) + 1 := by
          dsimp only [wh]; rwa [hfrac] at hwU
        obtain ⟨hgL, hgU⟩ := hg_enc (k / h) hh.2 hmN
        have hgb := hg_bd (k / h) hh.2 hmN
        have hgnn := gValQ_nonneg q (k / h)
        constructor
        · have hm := mul_le_mul hwL' hgL (Nat.cast_nonneg _) (by positivity)
          linarith only [hm]
        · have ht1 : ((wh h : ℕ) : ℚ) * ((ONE_S : ℚ) * gValQ q (k / h) - ((slot HW_S gL (k / h - 2) : ℕ) : ℚ)) ≤
              (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2) * (EG : ℚ) :=
            mul_le_mul hwL' (by linarith only [hgU]) (by linarith only [hgL]) (by positivity)
          have ht2 : ((ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2) - ((wh h : ℕ) : ℚ)) *
              ((ONE_S : ℚ) * gValQ q (k / h)) ≤ 1 * ((ONE_S : ℚ) * (Gmax : ℚ)) :=
            mul_le_mul (by linarith only [hwU']) (mul_le_mul_of_nonneg_left hgb hOp.le)
              (mul_nonneg hOp.le hgnn) (by norm_num)
          linarith only [ht1, ht2]
      have hsubM : k.divisors.filter (fun h => 2 ≤ k / h) ⊆ Icc 1 MMAX_S := fun h hh => by
        simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hh ⊢
        exact ⟨Nat.pos_of_dvd_of_pos hh.1.1 (Nat.pos_of_ne_zero hk0), div_le_mmax hk hh.1.1 hh.2⟩
      constructor
      · refine sum_le_sum fun h hh => ?_
        have h1 := (hterm h hh).1; unfold gValQ at h1; linarith only [h1]
      · have hdiff : (∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h),
              (ONE_S : ℚ) ^ 2 * ((h.totient : ℚ) / (h : ℚ) ^ 2 * gValQ q (k / h))) -
            (∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h),
              ((wh h : ℕ) : ℚ) * ((slot HW_S gL (k / h - 2) : ℕ) : ℚ)) ≤
            (ONE_S : ℚ) * (9 * (EG : ℚ) + (MMAX_S : ℚ) * (Gmax : ℚ)) := by
          rw [← sum_sub_distrib]
          calc _ ≤ ∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h),
                  (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2 * (EG : ℚ) + (Gmax : ℚ)) :=
                sum_le_sum fun h hh => (hterm h hh).2
            _ ≤ ∑ h ∈ Icc 1 MMAX_S,
                  (ONE_S : ℚ) * ((h.totient : ℚ) / (h : ℚ) ^ 2 * (EG : ℚ) + (Gmax : ℚ)) :=
                sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => by positivity
            _ = (ONE_S : ℚ) * ((∑ h ∈ Icc 1 MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2) * (EG : ℚ) +
                  (MMAX_S : ℚ) * (Gmax : ℚ)) := by
                rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, Nat.card_Icc,
                  show MMAX_S + 1 - 1 = MMAX_S by omega]
            _ ≤ _ := mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right sum_totient_div_sq_le_nine (Nat.cast_nonneg _)) le_rfl)
                hOp.le
        have heq_s : ∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h),
            (ONE_S : ℚ) ^ 2 * ((h.totient : ℚ) / (h : ℚ) ^ 2 * (((k / h : ℕ) : ℚ) ^ q / ((k / h : ℕ) : ℚ) ^ 2) * elemSym q (k / h)) =
            ∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h),
              (ONE_S : ℚ) ^ 2 * ((h.totient : ℚ) / (h : ℚ) ^ 2 * gValQ q (k / h)) :=
          sum_congr rfl fun h _ => by unfold gValQ; ring
        rw [heq_s]; linarith only [hdiff]
  have hnc : ∀ k < NMAX_S + 1, rawF k < 2 ^ W_S := fun k hk => by
    have hk_le : kCoeff q k ≤ 9 * (Gmax : ℚ) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [kCoeff_zero_n]; positivity
      · rw [kCoeff_eq_h_sum hq (Nat.pos_of_ne_zero hk0)]
        have hsubM : k.divisors.filter (fun h => 2 ≤ k / h) ⊆ Icc 1 MMAX_S := fun h hh => by
          simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hh ⊢
          exact ⟨Nat.pos_of_dvd_of_pos hh.1.1 (Nat.pos_of_ne_zero hk0), div_le_mmax (by omega) hh.1.1 hh.2⟩
        calc _ ≤ ∑ h ∈ k.divisors.filter (fun h => 2 ≤ k / h), (h.totient : ℚ) / (h : ℚ) ^ 2 * (Gmax : ℚ) :=
              sum_le_sum fun h hh => by
                have h1 := hg_bd (k / h) (mem_filter.1 hh).2 (le_trans (Nat.div_le_self _ _) (by omega))
                unfold gValQ at h1; rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ ∑ h ∈ Icc 1 MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2 * (Gmax : ℚ) :=
              sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => by positivity
          _ = (∑ h ∈ Icc 1 MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2) * (Gmax : ℚ) := by rw [← sum_mul]
          _ ≤ 9 * (Gmax : ℚ) := mul_le_mul_of_nonneg_right sum_totient_div_sq_le_nine (Nat.cast_nonneg _)
    have hq_lt : ((rawF k : ℕ) : ℚ) < ((2 ^ W_S : ℕ) : ℚ) := by
      have hr := le_trans (hraw_le k (by omega)).1 (mul_le_mul_of_nonneg_left hk_le (sq_nonneg _))
      have hpow : (ONE_S : ℚ) ^ 2 * (9 * (Gmax : ℚ)) < ((2 ^ W_S : ℕ) : ℚ) := by
        have hn2 : ONE_S ^ 2 * (9 * Gmax) < 2 ^ W_S := by
          rw [one_s_eq, ← pow_mul, show W_S = SH_S * 2 + (W_S - 2 * SH_S) by decide, pow_add]
          exact Nat.mul_lt_mul_of_pos_left hncG (by positivity)
        exact_mod_cast hn2
      linarith only [hr, hpow]
    exact_mod_cast hq_lt
  have hnlt : n < NMAX_S + 1 := by omega
  rw [slot_shrWS hn, hre, slot_sum W_S (NMAX_S + 1) _ hnc n]; simp only [hnlt, ↓reduceIte, ← one_s_eq]
  obtain ⟨hdL, hdU⟩ := nat_div_bounds_q (rawF n) one_s_pos
  obtain ⟨hrL, hrU⟩ := hraw_le n hn
  have h1 : ((rawF n : ℕ) : ℚ) / (ONE_S : ℚ) ≤ (ONE_S : ℚ) * kCoeff q n := by
    rw [div_le_iff₀ hOp]; linarith only [hrL]
  have h2 := le_div_add_of_mul_le hOp (by linarith only [hrU] :
    (ONE_S : ℚ) * ((ONE_S : ℚ) * kCoeff q n) ≤
      ((rawF n : ℕ) : ℚ) + (9 * (EG : ℚ) + (MMAX_S : ℚ) * (Gmax : ℚ)) * (ONE_S : ℚ))
  have hEKq : 1 + 9 * (EG : ℚ) + (MMAX_S : ℚ) * (Gmax : ℚ) ≤ (EK : ℚ) := by exact_mod_cast hEK
  exact ⟨le_trans hdL h1, by linarith only [hdU, h2, hEKq]⟩
end KSpec

private lemma pref_spec_gen (kL : ℕ) (fk : ℕ → ℚ) (hfk0 : fk 0 = 0) (Bk EK EP : ℕ)
    (hk_lt : kL < 2 ^ ((NMAX_S + 1) * W_S))
    (hk_enc : ∀ n ≤ NMAX_S, ((slot W_S kL n : ℕ) : ℚ) ≤ (ONE_S : ℚ) * fk n ∧
      (ONE_S : ℚ) * fk n ≤ ((slot W_S kL n : ℕ) : ℚ) + (EK : ℚ))
    (hk_bd : ∀ n ≤ NMAX_S, slot W_S kL n ≤ Bk * ONE_S)
    (hncB : (NMAX_S + 1) * Bk * ONE_S < 2 ^ W_S)
    (hEP : (NMAX_S + 1) * EK ≤ EP)
    {d : ℕ} (hd : d ≤ NMAX_S) :
    let pL := lowBits (Nat.mul kL onesW_S) ((NMAX_S + 1) * W_S)
    ((slot W_S pL d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * (∑ n ∈ Icc 1 d, fk n) ∧
    (ONE_S : ℚ) * (∑ n ∈ Icc 1 d, fk n) ≤ ((slot W_S pL d : ℕ) : ℚ) + (EP : ℚ) := by
  intro pL
  have ho_lt : onesW_S < 2 ^ ((NMAX_S + 1) * W_S) := repMask_lt (by decide) (by decide)
  have ho_sl : ∀ j < NMAX_S + 1, slot W_S onesW_S j = 1 := fun j hj => by
    unfold onesW_S; rw [slot_repMask (by decide) (by decide)]; simp only [hj, ↓reduceIte]
  have hnc : ∀ k < NMAX_S + 1,
      (∑ i ∈ range (k + 1), slot W_S kL i * slot W_S onesW_S (k - i)) < 2 ^ W_S := fun k hk => by
    calc _ ≤ ∑ _i ∈ range (k + 1), Bk * ONE_S := sum_le_sum fun i hi => by
          rw [ho_sl (k - i) (by omega), mul_one]; exact hk_bd i (by have := mem_range.1 hi; omega)
      _ = (k + 1) * (Bk * ONE_S) := by rw [sum_const, smul_eq_mul, card_range]
      _ ≤ (NMAX_S + 1) * Bk * ONE_S := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ W_S := hncB
  have hsl : slot W_S pL d = ∑ i ∈ range (d + 1), slot W_S kL i := by
    have hdlt : d < NMAX_S + 1 := by omega
    dsimp only [pL]; rw [slot_lowBits_mul]; simp only [hdlt, ↓reduceIte]
    rw [nat_mul', slot_mul_poly (by decide : 0 < W_S) hk_lt ho_lt hnc hdlt]
    exact sum_congr rfl fun i _ => by rw [ho_sl (d - i) (by omega), mul_one]
  have hsum_eq : ∑ i ∈ range (d + 1), fk i = ∑ n ∈ Icc 1 d, fk n := by
    rw [show range (d + 1) = insert 0 (Icc 1 d) by ext x; simp; omega,
      sum_insert (by simp), hfk0, zero_add]
  rw [hsl, ← hsum_eq, mul_sum, Nat.cast_sum]
  constructor
  · exact sum_le_sum fun i hi => (hk_enc i (by have := mem_range.1 hi; omega)).1
  · have h1 := sum_le_sum fun i (hi : i ∈ range (d + 1)) =>
      (hk_enc i (by have := mem_range.1 hi; omega)).2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range] at h1
    have h2 : ((d + 1 : ℕ) : ℚ) * (EK : ℚ) ≤ (EP : ℚ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right EK (by omega : d + 1 ≤ NMAX_S + 1)) hEP
    linarith only [h1, h2]

private lemma conv_shr_spec (x y : ℕ) (fx fy : ℕ → ℚ) (Bx By Ex Ey Ez : ℕ)
    (hx_lt : x < 2 ^ ((NMAX_S + 1) * W_S)) (hy_lt : y < 2 ^ ((NMAX_S + 1) * W_S))
    (hx_bd : ∀ i ≤ NMAX_S, slot W_S x i ≤ Bx * ONE_S)
    (hy_bd : ∀ i ≤ NMAX_S, slot W_S y i ≤ By * ONE_S)
    (hx_enc : ∀ i ≤ NMAX_S, ((slot W_S x i : ℕ) : ℚ) ≤ (ONE_S : ℚ) * fx i ∧
      (ONE_S : ℚ) * fx i ≤ ((slot W_S x i : ℕ) : ℚ) + (Ex : ℚ))
    (hy_enc : ∀ i ≤ NMAX_S, ((slot W_S y i : ℕ) : ℚ) ≤ (ONE_S : ℚ) * fy i ∧
      (ONE_S : ℚ) * fy i ≤ ((slot W_S y i : ℕ) : ℚ) + (Ey : ℚ))
    (hncB : (NMAX_S + 1) * Bx * By < 2 ^ (W_S - 2 * SH_S))
    (hExEy : Ex * Ey ≤ ONE_S)
    (hEz : 1 + (NMAX_S + 1) * (Bx * Ey + By * Ex + 1) ≤ Ez)
    {d : ℕ} (hd : d ≤ NMAX_S) :
    let z := shrWS (lowBits (Nat.mul x y) ((NMAX_S + 1) * W_S)) vMask_S
    ((slot W_S z d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * (∑ i ∈ range (d + 1), fx i * fy (d - i)) ∧
    (ONE_S : ℚ) * (∑ i ∈ range (d + 1), fx i * fy (d - i)) ≤
      ((slot W_S z d : ℕ) : ℚ) + (Ez : ℚ) := by
  intro z
  have hOp : (0 : ℚ) < (ONE_S : ℚ) := one_s_q_pos
  have hnc : ∀ k < NMAX_S + 1,
      (∑ i ∈ range (k + 1), slot W_S x i * slot W_S y (k - i)) < 2 ^ W_S := fun k hk => by
    calc _ ≤ ∑ _i ∈ range (k + 1), (Bx * ONE_S) * (By * ONE_S) := sum_le_sum fun i hi =>
          Nat.mul_le_mul (hx_bd i (by have := mem_range.1 hi; omega)) (hy_bd (k - i) (by omega))
      _ = (k + 1) * ((Bx * ONE_S) * (By * ONE_S)) := by rw [sum_const, smul_eq_mul, card_range]
      _ ≤ ONE_S ^ 2 * ((NMAX_S + 1) * Bx * By) := by
          have : (k + 1) ≤ NMAX_S + 1 := by omega
          calc (k + 1) * ((Bx * ONE_S) * (By * ONE_S))
              = ONE_S ^ 2 * ((k + 1) * Bx * By) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
      _ < 2 ^ W_S := by
          rw [one_s_eq, ← pow_mul, show W_S = SH_S * 2 + (W_S - 2 * SH_S) by decide, pow_add]
          exact Nat.mul_lt_mul_of_pos_left hncB (by positivity)
  have hsl : slot W_S z d = (∑ i ∈ range (d + 1), slot W_S x i * slot W_S y (d - i)) / ONE_S := by
    have hdlt : d < NMAX_S + 1 := by omega
    dsimp only [z]; rw [slot_shrWS hd, slot_lowBits_mul]; simp only [hdlt, ↓reduceIte]
    rw [nat_mul', slot_mul_poly (by decide : 0 < W_S) hx_lt hy_lt hnc hdlt, ← one_s_eq]
  rw [hsl]
  set S := ∑ i ∈ range (d + 1), slot W_S x i * slot W_S y (d - i)
  obtain ⟨hdL, hdU⟩ := nat_div_bounds_q S one_s_pos
  have hExEyQ : (Ex : ℚ) * (Ey : ℚ) ≤ (ONE_S : ℚ) := by exact_mod_cast hExEy
  have hSL : (S : ℚ) ≤ (ONE_S : ℚ) ^ 2 * (∑ i ∈ range (d + 1), fx i * fy (d - i)) := by
    dsimp only [S]; rw [mul_sum]; push_cast
    refine sum_le_sum fun i hi => ?_
    have hi' : i ≤ NMAX_S := by have := mem_range.1 hi; omega
    have hdi : d - i ≤ NMAX_S := by omega
    have hm := mul_le_mul (hx_enc i hi').1 (hy_enc (d - i) hdi).1 (Nat.cast_nonneg _)
      (le_trans (Nat.cast_nonneg _) (hx_enc i hi').1)
    linarith only [hm]
  have hSU : (ONE_S : ℚ) ^ 2 * (∑ i ∈ range (d + 1), fx i * fy (d - i)) ≤
      (S : ℚ) + (ONE_S : ℚ) * ((NMAX_S + 1 : ℕ) : ℚ) *
        ((Bx : ℚ) * (Ey : ℚ) + (By : ℚ) * (Ex : ℚ) + 1) := by
    dsimp only [S]; rw [mul_sum]; push_cast
    have hstep : ∑ i ∈ range (d + 1), (ONE_S : ℚ) ^ 2 * (fx i * fy (d - i)) ≤
        ∑ i ∈ range (d + 1), (((slot W_S x i : ℕ) : ℚ) * ((slot W_S y (d - i) : ℕ) : ℚ) +
          (ONE_S : ℚ) * ((Bx : ℚ) * (Ey : ℚ) + (By : ℚ) * (Ex : ℚ) + 1)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ NMAX_S := by have := mem_range.1 hi; omega
      have hdi : d - i ≤ NMAX_S := by omega
      have hxb : ((slot W_S x i : ℕ) : ℚ) ≤ (Bx : ℚ) * (ONE_S : ℚ) := by exact_mod_cast hx_bd i hi'
      have hyb : ((slot W_S y (d - i) : ℕ) : ℚ) ≤ (By : ℚ) * (ONE_S : ℚ) := by exact_mod_cast hy_bd (d - i) hdi
      have hm := mul_le_mul (hx_enc i hi').2 (hy_enc (d - i) hdi).2
        (le_trans (Nat.cast_nonneg _) (hy_enc (d - i) hdi).1) (by positivity)
      have t1 : ((slot W_S x i : ℕ) : ℚ) * (Ey : ℚ) ≤ (Bx : ℚ) * (ONE_S : ℚ) * (Ey : ℚ) :=
        mul_le_mul_of_nonneg_right hxb (Nat.cast_nonneg _)
      have t2 : ((slot W_S y (d - i) : ℕ) : ℚ) * (Ex : ℚ) ≤ (By : ℚ) * (ONE_S : ℚ) * (Ex : ℚ) :=
        mul_le_mul_of_nonneg_right hyb (Nat.cast_nonneg _)
      linarith only [hm, t1, t2, hExEyQ]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range] at hstep
    have hd1 : ((d + 1 : ℕ) : ℚ) ≤ ((NMAX_S + 1 : ℕ) : ℚ) := by exact_mod_cast (show d + 1 ≤ NMAX_S + 1 by omega)
    have hnn : 0 ≤ (ONE_S : ℚ) * ((Bx : ℚ) * (Ey : ℚ) + (By : ℚ) * (Ex : ℚ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hd1 hnn
    push_cast at hstep hmul
    linarith only [hstep, hmul]
  have h1 : (S : ℚ) / (ONE_S : ℚ) ≤ (ONE_S : ℚ) * (∑ i ∈ range (d + 1), fx i * fy (d - i)) := by
    rw [div_le_iff₀ hOp]; linarith only [hSL]
  have h2 := le_div_add_of_mul_le hOp (by linarith only [hSU] :
    (ONE_S : ℚ) * ((ONE_S : ℚ) * (∑ i ∈ range (d + 1), fx i * fy (d - i))) ≤
      (S : ℚ) + ((NMAX_S + 1 : ℕ) : ℚ) * ((Bx : ℚ) * (Ey : ℚ) + (By : ℚ) * (Ex : ℚ) + 1) * (ONE_S : ℚ))
  have hEzQ : 1 + ((NMAX_S + 1 : ℕ) : ℚ) * ((Bx : ℚ) * (Ey : ℚ) + (By : ℚ) * (Ex : ℚ) + 1) ≤ (Ez : ℚ) := by
    exact_mod_cast hEz
  exact ⟨le_trans hdL h1, by linarith only [hdU, h2, hEzQ]⟩

private lemma finite_signs_up_to_1819 :
    (∀ d, 7 ≤ d → d ≤ 304 → a_coeff d 1 < 0) ∧
    (∀ d, 4 ≤ d → d ≤ 1214 → 0 < a_coeff d 3) ∧
    (∀ d, 1215 ≤ d → d ≤ 1819 → a_coeff d 3 < 0) := by
  have hrows : ∀ d ≤ NMAX_S,
      checkRow d (slot W_S k1L_S d) (slot W_S k2L_S d) (slot W_S c1L_S d)
        (slot W_S p2L_S d) (slot W_S p3L_S d) (slot W_S s2L_S d)
        (slot W_S c1k2L_S d) (slot W_S k1s2L_S d) = true := fun d hd => by
    have h := checkSignTree_sound 0 k1L_S k2L_S c1L_S p2L_S p3L_S s2L_S c1k2L_S k1s2L_S
      11 (NMAX_S + 1) (by decide) checkSignTree_S_true d (by omega)
    simpa only [zero_add] using h
  have hB : ∀ d ≤ NMAX_S,
      slot W_S k1L_S d ≤ 2 * ONE_S ∧ slot W_S k2L_S d ≤ 60 * ONE_S ∧
      slot W_S c1L_S d ≤ 80 * ONE_S ∧ slot W_S s2L_S d ≤ 5000 * ONE_S := fun d hd => by
    have hr := hrows d hd; unfold checkRow at hr
    simp only [Bool.and_eq_true] at hr
    exact ⟨Nat.le_of_ble_eq_true hr.1.1.1.1.1, Nat.le_of_ble_eq_true hr.1.1.1.1.2,
      Nat.le_of_ble_eq_true hr.1.1.1.2, Nat.le_of_ble_eq_true hr.1.1.2⟩
  have hg_lt : ∀ (q G : ℕ) (h1 h2 h3 : ℕ), G * ONE_S < 2 ^ HW_S →
      (∀ m, 2 ≤ m → m ≤ NMAX_S →
        ((gCell q m (slot HW_S h1 (m - 2)) (slot HW_S h2 (m - 2)) (slot HW_S h3 (m - 2)) : ℕ) : ℚ) ≤
          (ONE_S : ℚ) * (G : ℚ)) →
      ∀ m, 2 ≤ m → m ≤ NMAX_S →
        gCell q m (slot HW_S h1 (m - 2)) (slot HW_S h2 (m - 2)) (slot HW_S h3 (m - 2)) < 2 ^ HW_S :=
    fun q G h1 h2 h3 hlt hle m hm2 hm => by
      have hq : ((gCell q m (slot HW_S h1 (m - 2)) (slot HW_S h2 (m - 2)) (slot HW_S h3 (m - 2)) : ℕ) : ℚ) ≤
          ((G * ONE_S : ℕ) : ℚ) := by push_cast; linarith only [hle m hm2 hm]
      exact lt_of_le_of_lt (by exact_mod_cast hq) hlt
  have hslot0 : ∀ i, slot HW_S 0 i = 0 := fun i => by simp [slot]
  have hg1e : ∀ m, 2 ≤ m → m ≤ NMAX_S →
      ((slot HW_S g1L_S (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 1 m ∧
      (ONE_S : ℚ) * gValQ 1 m ≤ ((slot HW_S g1L_S (m - 2) : ℕ) : ℚ) + (EG1_S : ℚ) := fun m hm2 hm => by
    have hi : m - 2 < NM_S := by have : NMAX_S = 1819 := rfl; have : NM_S = 1818 := rfl; omega
    unfold g1L_S
    rw [slot_gL_eq 1 h1L_S 0 0 (hg_lt 1 5 h1L_S 0 0 (by decide) fun k hk2 hk => by
      simp only [hslot0]; have ⟨b, l, _⟩ := (g123_cell_specs hk2 hk).1
      exact le_trans l (mul_le_mul_of_nonneg_left b one_s_q_pos.le)) hi,
      show 2 + (m - 2) = m by omega, hslot0]
    exact (g123_cell_specs hm2 hm).1.2
  have hg2e : ∀ m, 2 ≤ m → m ≤ NMAX_S →
      ((slot HW_S g2L_S (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 2 m ∧
      (ONE_S : ℚ) * gValQ 2 m ≤ ((slot HW_S g2L_S (m - 2) : ℕ) : ℚ) + (EG2_S : ℚ) := fun m hm2 hm => by
    have hi : m - 2 < NM_S := by have : NMAX_S = 1819 := rfl; have : NM_S = 1818 := rfl; omega
    unfold g2L_S
    rw [slot_gL_eq 2 h1L_S h2L_S 0 (hg_lt 2 41 h1L_S h2L_S 0 (by decide) fun k hk2 hk => by
      simp only [hslot0]; have ⟨b, l, _⟩ := (g123_cell_specs hk2 hk).2.1
      exact le_trans l (mul_le_mul_of_nonneg_left b one_s_q_pos.le)) hi,
      show 2 + (m - 2) = m by omega, hslot0]
    exact (g123_cell_specs hm2 hm).2.1.2
  have hg3e : ∀ m, 2 ≤ m → m ≤ NMAX_S →
      ((slot HW_S g3L_S (m - 2) : ℕ) : ℚ) ≤ (ONE_S : ℚ) * gValQ 3 m ∧
      (ONE_S : ℚ) * gValQ 3 m ≤ ((slot HW_S g3L_S (m - 2) : ℕ) : ℚ) + (EG3_S : ℚ) := fun m hm2 hm => by
    have hi : m - 2 < NM_S := by have : NMAX_S = 1819 := rfl; have : NM_S = 1818 := rfl; omega
    unfold g3L_S
    rw [slot_gL_eq 3 h1L_S h2L_S h3L_S (hg_lt 3 223000 h1L_S h2L_S h3L_S (by decide) fun k hk2 hk => by
      have ⟨b, l, _⟩ := (g123_cell_specs hk2 hk).2.2
      exact le_trans l (mul_le_mul_of_nonneg_left b one_s_q_pos.le)) hi,
      show 2 + (m - 2) = m by omega]
    exact (g123_cell_specs hm2 hm).2.2.2
  have hk1 : ∀ n ≤ NMAX_S, ((slot W_S k1L_S n : ℕ) : ℚ) ≤ (ONE_S : ℚ) * kCoeff 1 n ∧
      (ONE_S : ℚ) * kCoeff 1 n ≤ ((slot W_S k1L_S n : ℕ) : ℚ) + (EK1_S : ℚ) := fun n hn =>
    kL_spec_gen 1 g1L_S 5 EG1_S EK1_S (by omega) (fun m h2 hN => (g123_cell_specs h2 hN).1.1)
      hg1e (by decide) (by decide) hn
  have hk2 : ∀ n ≤ NMAX_S, ((slot W_S k2L_S n : ℕ) : ℚ) ≤ (ONE_S : ℚ) * kCoeff 2 n ∧
      (ONE_S : ℚ) * kCoeff 2 n ≤ ((slot W_S k2L_S n : ℕ) : ℚ) + (EK2_S : ℚ) := fun n hn =>
    kL_spec_gen 2 g2L_S 41 EG2_S EK2_S (by omega) (fun m h2 hN => (g123_cell_specs h2 hN).2.1.1)
      hg2e (by decide) (by decide) hn
  have hk3 : ∀ n ≤ NMAX_S, ((slot W_S k3L_S n : ℕ) : ℚ) ≤ (ONE_S : ℚ) * kCoeff 3 n ∧
      (ONE_S : ℚ) * kCoeff 3 n ≤ ((slot W_S k3L_S n : ℕ) : ℚ) + (EK3_S : ℚ) := fun n hn =>
    kL_spec_gen 3 g3L_S 223000 EG3_S EK3_S (by omega) (fun m h2 hN => (g123_cell_specs h2 hN).2.2.1)
      hg3e (by decide) (by decide) hn
  have hk3_bd : ∀ n ≤ NMAX_S, slot W_S k3L_S n ≤ 2007000 * ONE_S := fun n hn => by
    have hq : kCoeff 3 n ≤ 2007000 := by
      rcases eq_or_ne n 0 with rfl | h0
      · rw [kCoeff_zero_n]; norm_num
      · rw [kCoeff_eq_h_sum (by omega) (Nat.pos_of_ne_zero h0)]
        have hsubM : n.divisors.filter (fun h => 2 ≤ n / h) ⊆ Icc 1 MMAX_S := fun h hh => by
          simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hh ⊢
          have hhp := Nat.pos_of_dvd_of_pos hh.1.1 (Nat.pos_of_ne_zero h0)
          have hmul := Nat.mul_div_cancel' hh.1.1
          have hnm : NMAX_S = 1819 := rfl; have hmm : MMAX_S = 909 := rfl; exact ⟨hhp, by nlinarith⟩
        calc _ ≤ ∑ h ∈ Icc 1 MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2 * 223000 :=
              le_trans (sum_le_sum fun h hh => by
                have h1 := (g123_cell_specs (mem_filter.1 hh).2 (le_trans (Nat.div_le_self _ _) hn)).2.2.1
                unfold gValQ at h1; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity))
                (sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => by positivity)
          _ = (∑ h ∈ Icc 1 MMAX_S, (h.totient : ℚ) / (h : ℚ) ^ 2) * 223000 := by rw [← sum_mul]
          _ ≤ 9 * 223000 := mul_le_mul_of_nonneg_right sum_totient_div_sq_le_nine (by norm_num)
          _ = 2007000 := by norm_num
    have := le_trans (hk3 n hn).1 (mul_le_mul_of_nonneg_left hq one_s_q_pos.le)
    exact_mod_cast (show ((slot W_S k3L_S n : ℕ) : ℚ) ≤ ((2007000 * ONE_S : ℕ) : ℚ) by
      push_cast; linarith only [this])
  have hc1 : ∀ d ≤ NMAX_S, ((slot W_S c1L_S d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * C_coeff d 1 ∧
      (ONE_S : ℚ) * C_coeff d 1 ≤ ((slot W_S c1L_S d : ℕ) : ℚ) + (EC1_S : ℚ) := fun d hd => by
    rw [C_coeff_one_eq]; exact pref_spec_gen k1L_S (kCoeff 1) (kCoeff_zero_n 1) 2 EK1_S EC1_S
      (shrWS_lt _) hk1 (fun n hn => (hB n hn).1) (by decide) (by decide) hd
  have hp2 : ∀ d ≤ NMAX_S, ((slot W_S p2L_S d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * Psum 2 d ∧
      (ONE_S : ℚ) * Psum 2 d ≤ ((slot W_S p2L_S d : ℕ) : ℚ) + (EP2_S : ℚ) := fun d hd =>
    pref_spec_gen k2L_S (kCoeff 2) (kCoeff_zero_n 2) 60 EK2_S EP2_S
      (shrWS_lt _) hk2 (fun n hn => (hB n hn).2.1) (by decide) (by decide) hd
  have hp3 : ∀ d ≤ NMAX_S, ((slot W_S p3L_S d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * Psum 3 d ∧
      (ONE_S : ℚ) * Psum 3 d ≤ ((slot W_S p3L_S d : ℕ) : ℚ) + (EP3_S : ℚ) := fun d hd =>
    pref_spec_gen k3L_S (kCoeff 3) (kCoeff_zero_n 3) 2007000 EK3_S EP3_S
      (shrWS_lt _) hk3 hk3_bd (by decide) (by decide) hd
  have hconv_flip : ∀ (f g : ℕ → ℚ) (_ : g 0 = 0) (d : ℕ),
      ∑ i ∈ range (d + 1), f i * g (d - i) = ∑ n ∈ Icc 1 d, g n * f (d - n) := fun f g hg0 d => by
    rw [show ∑ i ∈ range (d + 1), f i * g (d - i) = ∑ n ∈ range (d + 1), g n * f (d - n) by
      refine sum_bij (fun i _ => d - i) (fun i hi => mem_range.2 (by have := mem_range.1 hi; omega))
        (fun i₁ h1 i₂ h2 he => by have := mem_range.1 h1; have := mem_range.1 h2; omega)
        (fun n hn => ⟨d - n, mem_range.2 (by have := mem_range.1 hn; omega), by have := mem_range.1 hn; omega⟩)
        (fun i hi => by rw [show d - (d - i) = i by have := mem_range.1 hi; omega, mul_comm])]
    rw [show range (d + 1) = insert 0 (Icc 1 d) by ext x; simp; omega, sum_insert (by simp), hg0, zero_mul, zero_add]
  have hc1_lt : c1L_S < 2 ^ ((NMAX_S + 1) * W_S) := by
    unfold c1L_S; rw [lowBits_eq]; exact Nat.mod_lt _ (by positivity)
  have hs2 : ∀ d ≤ NMAX_S, ((slot W_S s2L_S d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * S2sum d ∧
      (ONE_S : ℚ) * S2sum d ≤ ((slot W_S s2L_S d : ℕ) : ℚ) + (ES2_S : ℚ) := fun d hd => by
    have h := conv_shr_spec c1L_S k1L_S (fun i => C_coeff i 1) (kCoeff 1) 80 2 EC1_S EK1_S ES2_S
      hc1_lt (shrWS_lt _) (fun i hi => (hB i hi).2.2.1) (fun i hi => (hB i hi).1) hc1 hk1
      (by decide) (by decide) (by decide) hd
    rwa [hconv_flip _ _ (kCoeff_zero_n 1) d] at h
  have hck : ∀ d ≤ NMAX_S,
      ((slot W_S c1k2L_S d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * (∑ n ∈ Icc 1 d, kCoeff 2 n * C_coeff (d - n) 1) ∧
      (ONE_S : ℚ) * (∑ n ∈ Icc 1 d, kCoeff 2 n * C_coeff (d - n) 1) ≤
        ((slot W_S c1k2L_S d : ℕ) : ℚ) + (EC1K2_S : ℚ) := fun d hd => by
    have h := conv_shr_spec c1L_S k2L_S (fun i => C_coeff i 1) (kCoeff 2) 80 60 EC1_S EK2_S EC1K2_S
      hc1_lt (shrWS_lt _) (fun i hi => (hB i hi).2.2.1) (fun i hi => (hB i hi).2.1) hc1 hk2
      (by decide) (by decide) (by decide) hd
    rwa [hconv_flip _ _ (kCoeff_zero_n 2) d] at h
  have hks : ∀ d ≤ NMAX_S,
      ((slot W_S k1s2L_S d : ℕ) : ℚ) ≤ (ONE_S : ℚ) * (∑ n ∈ Icc 1 d, kCoeff 1 n * S2sum (d - n)) ∧
      (ONE_S : ℚ) * (∑ n ∈ Icc 1 d, kCoeff 1 n * S2sum (d - n)) ≤
        ((slot W_S k1s2L_S d : ℕ) : ℚ) + (EK1S2_S : ℚ) := fun d hd => by
    have h := conv_shr_spec k1L_S s2L_S (kCoeff 1) S2sum 2 5000 EK1_S ES2_S EK1S2_S
      (shrWS_lt _) (shrWS_lt _) (fun i hi => (hB i hi).1) (fun i hi => (hB i hi).2.2.2) hk1 hs2
      (by decide) (by decide) (by decide) hd
    have h0 : ∑ i ∈ range (d + 1), kCoeff 1 i * S2sum (d - i) =
        ∑ n ∈ Icc 1 d, kCoeff 1 n * S2sum (d - n) := by
      rw [show range (d + 1) = insert 0 (Icc 1 d) by ext x; simp; omega,
        sum_insert (by simp), kCoeff_zero_n, zero_mul, zero_add]
    rwa [h0] at h
  have hch_eq : ∀ d, 4 ≤ d →
      (d - 1) * (d - 2) * (d - 3) / 6 = (d - 1).choose 3 ∧
      (d - 2) * (d - 3) / 2 = (d - 2).choose 2 := fun d hd => by
    constructor
    · have h := Nat.descFactorial_eq_factorial_mul_choose (d - 1) 3
      simp [Nat.descFactorial_succ, Nat.factorial] at h
      rw [show d - 1 - 1 = d - 2 by omega, show d - 1 - 2 = d - 3 by omega] at h
      rw [show (d - 1) * (d - 2) * (d - 3) = 6 * (d - 1).choose 3 by linarith only [h],
        Nat.mul_div_cancel_left _ (by decide)]
    · have h := Nat.descFactorial_eq_factorial_mul_choose (d - 2) 2
      simp [Nat.descFactorial_succ, Nat.factorial] at h
      rw [show d - 2 - 1 = d - 3 by omega] at h
      rw [show (d - 2) * (d - 3) = 2 * (d - 2).choose 2 by linarith only [h],
        Nat.mul_div_cancel_left _ (by decide)]
  have hOp := one_s_q_pos
  have hc23 : ∀ d ≤ NMAX_S,
      let c2L := slot W_S p2L_S d + slot W_S s2L_S d / 2
      let c3L := slot W_S p3L_S d + slot W_S c1k2L_S d + slot W_S k1s2L_S d / 6
      ((c2L : ℕ) : ℚ) ≤ (ONE_S : ℚ) * C_coeff d 2 ∧
      (ONE_S : ℚ) * C_coeff d 2 ≤ ((c2L : ℕ) : ℚ) + (EC2_S : ℚ) ∧
      ((c3L : ℕ) : ℚ) ≤ (ONE_S : ℚ) * C_coeff d 3 ∧
      (ONE_S : ℚ) * C_coeff d 3 ≤ ((c3L : ℕ) : ℚ) + (EC3_S : ℚ) := fun d hd => by
    obtain ⟨p2l, p2u⟩ := hp2 d hd; obtain ⟨s2l, s2u⟩ := hs2 d hd
    obtain ⟨p3l, p3u⟩ := hp3 d hd; obtain ⟨ckl, cku⟩ := hck d hd; obtain ⟨ksl, ksu⟩ := hks d hd
    obtain ⟨d2l, d2u⟩ := nat_div_bounds_q (slot W_S s2L_S d) (by decide : 0 < 2)
    obtain ⟨d6l, d6u⟩ := nat_div_bounds_q (slot W_S k1s2L_S d) (by decide : 0 < 6)
    rw [C_coeff_two_eq, C_coeff_three_eq]; dsimp only; push_cast
    have he2 : (EP2_S : ℚ) + (ES2_S : ℚ) / 2 + 1 ≤ (EC2_S : ℚ) := by norm_num [EP2_S, ES2_S, EC2_S]
    have he3 : (EP3_S : ℚ) + (EC1K2_S : ℚ) + (EK1S2_S : ℚ) / 6 + 1 ≤ (EC3_S : ℚ) := by
      norm_num [EP3_S, EC1K2_S, EK1S2_S, EC3_S]
    exact ⟨by linarith only [p2l, s2l, d2l], by linarith only [p2u, s2u, d2u, he2],
      by linarith only [p3l, ckl, ksl, d6l], by linarith only [p3u, cku, ksu, d6u, he3]⟩
  refine ⟨fun d h7 h304 => ?_, fun d h4 h1214 => ?_, fun d h1215 h1819 => ?_⟩
  · have hr := hrows d (by have : NMAX_S = 1819 := rfl; omega)
    unfold checkRow at hr; simp only [Bool.and_eq_true] at hr
    have hcond : (Nat.ble 7 d && Nat.ble d 304) = true := by
      rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le h7, Nat.ble_eq_true_of_le h304⟩
    have ha1 := hr.1.2; rw [hcond] at ha1
    have hlt : 2 * (slot W_S c1L_S d + EC1_S) < (d - 1) * ONE_S := by
      have := Nat.le_of_ble_eq_true ha1; simp only [nat_add', nat_mul', nat_sub'] at this; omega
    have hltQ : 2 * (((slot W_S c1L_S d : ℕ) : ℚ) + (EC1_S : ℚ)) < ((d - 1 : ℕ) : ℚ) * (ONE_S : ℚ) := by
      exact_mod_cast hlt
    have hmul : (ONE_S : ℚ) * a_coeff d 1 < 0 := by
      rw [a_coeff_one_formula (by omega)]
      linarith only [hltQ, (hc1 d (by have : NMAX_S = 1819 := rfl; omega)).2]
    exact (mul_neg_iff.1 hmul).resolve_right (fun h => by linarith only [h.1, hOp]) |>.2
  · have hdN : d ≤ NMAX_S := by have : NMAX_S = 1819 := rfl; omega
    have hr := hrows d hdN; unfold checkRow at hr; simp only [Bool.and_eq_true] at hr
    have ha3 := hr.2
    rw [Nat.ble_eq_true_of_le h4, Nat.ble_eq_true_of_le h1214] at ha3
    have hlt := Nat.le_of_ble_eq_true ha3
    simp only [nat_add', nat_mul', nat_sub', nat_div', nat_shr, pow_one] at hlt
    obtain ⟨he3, he2⟩ := hch_eq d h4; rw [he3, he2] at hlt
    have hltQ : ((Nat.choose (d - 1) 3 : ℕ) : ℚ) * (ONE_S : ℚ) +
        4 * ((d - 3 : ℕ) : ℚ) * (((slot W_S p2L_S d + slot W_S s2L_S d / 2 : ℕ) : ℚ) + (EC2_S : ℚ)) <
        2 * ((Nat.choose (d - 2) 2 : ℕ) : ℚ) * ((slot W_S c1L_S d : ℕ) : ℚ) +
        8 * ((slot W_S p3L_S d + slot W_S c1k2L_S d + slot W_S k1s2L_S d / 6 : ℕ) : ℚ) := by
      exact_mod_cast (show _ < _ by omega)
    obtain ⟨_, c2u, c3l, _⟩ := hc23 d hdN
    have hc1l := (hc1 d hdN).1
    have ht1 : 2 * (Nat.choose (d - 2) 2 : ℚ) * ((slot W_S c1L_S d : ℕ) : ℚ) ≤
        2 * (Nat.choose (d - 2) 2 : ℚ) * ((ONE_S : ℚ) * C_coeff d 1) :=
      mul_le_mul_of_nonneg_left hc1l (by positivity)
    have ht2 : 4 * ((d - 3 : ℕ) : ℚ) * ((ONE_S : ℚ) * C_coeff d 2) ≤
        4 * ((d - 3 : ℕ) : ℚ) * (((slot W_S p2L_S d + slot W_S s2L_S d / 2 : ℕ) : ℚ) + (EC2_S : ℚ)) :=
      mul_le_mul_of_nonneg_left c2u (by positivity)
    have hmul : 0 < (ONE_S : ℚ) * a_coeff d 3 := by
      rw [a_coeff_three_formula h4]; linarith only [hltQ, ht1, ht2, c3l]
    exact (mul_pos_iff.1 hmul).resolve_right (fun h => by linarith only [h.1, hOp]) |>.2
  · have hdN : d ≤ NMAX_S := by have : NMAX_S = 1819 := rfl; omega
    have hr := hrows d hdN; unfold checkRow at hr; simp only [Bool.and_eq_true] at hr
    have ha3 := hr.2
    have hbf : Nat.ble d 1214 = false := by
      cases hb : Nat.ble d 1214 with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega
    rw [Nat.ble_eq_true_of_le (by omega : 4 ≤ d), hbf] at ha3
    have hlt := Nat.le_of_ble_eq_true ha3
    simp only [nat_add', nat_mul', nat_sub', nat_div', nat_shr, pow_one] at hlt
    obtain ⟨he3, he2⟩ := hch_eq d (by omega); rw [he3, he2] at hlt
    have hltQ : 2 * ((Nat.choose (d - 2) 2 : ℕ) : ℚ) * (((slot W_S c1L_S d : ℕ) : ℚ) + (EC1_S : ℚ)) +
        8 * (((slot W_S p3L_S d + slot W_S c1k2L_S d + slot W_S k1s2L_S d / 6 : ℕ) : ℚ) + (EC3_S : ℚ)) <
        ((Nat.choose (d - 1) 3 : ℕ) : ℚ) * (ONE_S : ℚ) +
        4 * ((d - 3 : ℕ) : ℚ) * ((slot W_S p2L_S d + slot W_S s2L_S d / 2 : ℕ) : ℚ) := by
      exact_mod_cast (show _ < _ by omega)
    obtain ⟨c2l, _, _, c3u⟩ := hc23 d hdN
    have hc1u := (hc1 d hdN).2
    have ht1 : 2 * (Nat.choose (d - 2) 2 : ℚ) * ((ONE_S : ℚ) * C_coeff d 1) ≤
        2 * (Nat.choose (d - 2) 2 : ℚ) * (((slot W_S c1L_S d : ℕ) : ℚ) + (EC1_S : ℚ)) :=
      mul_le_mul_of_nonneg_left hc1u (by positivity)
    have ht2 : 4 * ((d - 3 : ℕ) : ℚ) * ((slot W_S p2L_S d + slot W_S s2L_S d / 2 : ℕ) : ℚ) ≤
        4 * ((d - 3 : ℕ) : ℚ) * ((ONE_S : ℚ) * C_coeff d 2) :=
      mul_le_mul_of_nonneg_left c2l (by positivity)
    have hmul : (ONE_S : ℚ) * a_coeff d 3 < 0 := by
      rw [a_coeff_three_formula (by omega)]; linarith only [hltQ, ht1, ht2, c3u]
    exact (mul_neg_iff.1 hmul).resolve_right (fun h => by linarith only [h.1, hOp]) |>.2

private lemma k1_small_vals :
    kCoeff 1 1 = 0 ∧ kCoeff 1 2 = 1 / 2 ∧ kCoeff 1 3 = 1 / 2 ∧
    kCoeff 1 4 = 7 / 12 ∧ kCoeff 1 5 = 5 / 12 ∧ kCoeff 1 6 = 37 / 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kCoeff_eq_h_sum (by omega) (by omega)]; decide
  · rw [kCoeff_eq_h_sum (by omega) (by omega)]
    rw [show (2 : ℕ).divisors.filter (fun h => 2 ≤ 2 / h) = {1} by decide]
    norm_num [elemSym_one, harm]
  · rw [kCoeff_eq_h_sum (by omega) (by omega)]
    rw [show (3 : ℕ).divisors.filter (fun h => 2 ≤ 3 / h) = {1} by decide]
    norm_num [elemSym_one, harm, show Ico (1 : ℕ) 3 = {1, 2} by decide]
  · rw [kCoeff_eq_h_sum (by omega) (by omega)]
    rw [show (4 : ℕ).divisors.filter (fun h => 2 ≤ 4 / h) = {1, 2} by decide]
    norm_num [elemSym_one, harm, show Ico (1 : ℕ) 4 = {1, 2, 3} by decide]
  · rw [kCoeff_eq_h_sum (by omega) (by omega)]
    rw [show (5 : ℕ).divisors.filter (fun h => 2 ≤ 5 / h) = {1} by decide]
    norm_num [elemSym_one, harm, show Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide]
  · rw [kCoeff_eq_h_sum (by omega) (by omega)]
    rw [show (6 : ℕ).divisors.filter (fun h => 2 ≤ 6 / h) = {1, 2, 3} by decide]
    norm_num [elemSym_one, harm, show Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide,
      show Ico (1 : ℕ) 3 = {1, 2} by decide, show Nat.totient 3 = 2 by decide]

lemma a_coeff_small_j1 :
    a_coeff 2 1 = 0 ∧ a_coeff 3 1 = 0 ∧ a_coeff 5 1 = 0 ∧
    0 < a_coeff 4 1 ∧ 0 < a_coeff 6 1 := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k1_small_vals
  have hP : ∀ d, 1 ≤ d → a_coeff d 1 = -((d - 1 : ℕ) : ℚ) + 2 * ∑ n ∈ Icc 1 d, kCoeff 1 n := fun d hd => by
    rw [a_coeff_one_formula hd, C_coeff_one_eq]; unfold Psum; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 2 (by omega), show Icc (1 : ℕ) 2 = {1, 2} by decide]; norm_num [k1, k2]
  · rw [hP 3 (by omega), show Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; norm_num [k1, k2, k3]
  · rw [hP 5 (by omega), show Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]; norm_num [k1, k2, k3, k4, k5]
  · rw [hP 4 (by omega), show Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; norm_num [k1, k2, k3, k4]
  · rw [hP 6 (by omega), show Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]; norm_num [k1, k2, k3, k4, k5, k6]

/-- Exact value `a_{7,1} = -1/15` (used by `NonVacuityStatement` in `Master.lean`). -/
theorem a_coeff_7_1_eq : a_coeff 7 1 = -1 / 15 := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k1_small_vals
  have k7 : kCoeff 1 7 = 7 / 20 := by
    rw [kCoeff_eq_h_sum (by omega) (by omega),
      show (7 : ℕ).divisors.filter (fun h => 2 ≤ 7 / h) = {1} by decide]
    norm_num [elemSym_one, harm, show Ico (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6} by decide]
  rw [a_coeff_one_formula (by omega), C_coeff_one_eq, Psum,
    show Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
  norm_num [k1, k2, k3, k4, k5, k6, k7]

/-- **Full Proof of `MainTheorem2Statement` (`arXiv:2609.06096v2`, flat `v2` numbering):**
    complete `j = 1` sign classification, sharp `j = 3` transition at `d = 1215`,
    finite-repair cone exclusion at `d = 1215`, general `O_j(d^{j-1} (log d)^{max(j,3)})`
    asymptotic, eventual negativity of every odd coordinate `a_{d, 2k+1}`, and
    insufficiency of every truncated repair family `finiteRepairFamily d R c`. -/
theorem mainTheorem2_proved : MainTheorem2Statement := by
  obtain ⟨ha2, ha3, ha5, ha4, ha6⟩ := a_coeff_small_j1
  obtain ⟨h1_fin, h3_pos, h3_neg_fin⟩ := finite_signs_up_to_1819
  have ha1_neg : ∀ d : ℕ, 7 ≤ d → a_coeff d 1 < 0 := fun d hd => by
    by_cases h : d ≤ 304
    · exact h1_fin d hd h
    · exact a_coeff_one_neg_ge_305 d (by omega)
  have ha3_neg : ∀ d : ℕ, 1215 ≤ d → a_coeff d 3 < 0 := fun d hd => by
    by_cases h : d ≤ 1819
    · exact h3_neg_fin d hd h
    · exact a_coeff_three_neg_ge_1820 d (by omega)
  have ha1215 : a_coeff 1215 3 < 0 := ha3_neg 1215 le_rfl
  exact ⟨⟨ha2, ha3, ha5, ha4, ha6, ha1_neg⟩, h3_pos, ha1215, ha3_neg,
    fun c _ => not_in_finiteRepairFamily_of_neg (d := 1215) (R := 3) (j := 3)
      (by omega) le_rfl (by omega) ha1215,
    a_coeff_asymptotic, a_coeff_odd_eventually_neg, finite_repair_family_insufficient⟩

end Permutahedra132213.SingleRepairDisproof
