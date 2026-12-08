import Lean
import Permutahedra132213

/-!
Dual-tier fail-closed axiom, computability, compiler-override, and specification-lock audit
for `Permutahedra132213` (Lean 4.36.0 + Mathlib4 v4.36.0).

1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between `Permutahedra132213.permutahedra_master_proved` (in `Permutahedra132213/Master.lean`)
   and all five headline propositions isolated in the proof-free module
   `Permutahedra132213/Permutahedra132213Statement.lean`, plus explicit `∀` unfolding of
   Conjecture 26 (`v2`) and the Section 10 single-repair threshold `a_{1215,3} < 0`.
2. **Tier 1 — Core computable pure-`Nat` certifiers & `rfl` witnesses (strictly `{propext}`):**
   checks `runSWAR`, `cert_swar_d15`, `cert_swar_d229`, `checkA1A3Cert`, `checkA1A3Cert_true`,
   `checkPhiCert`, `checkPhiCert_true`, `dyPowFast` (strictly inside `[propext]` — zero
   `Classical.choice`, zero `Quot.sound`), and confirms `z2Cert1..z2Cert8` use zero axioms `[]`,
   together with `!Lean.isNoncomputable env decl` and `!info.isUnsafe`.
3. **Tier 2 — Standard-axiom certifier (`checkZ2Cert`) & principal theorems:**
   checks `checkZ2Cert`, `z2Cert1_ok..z2Cert8_ok` (which depend on well-founded recursion via
   `dyPowSqCe`), all 6 master theorems, and principal theorems spanning the remaining 19 proof modules
   (`FiniteCertCore`/`Run` directly in Tier 1; all 21 proof modules covered across Tiers 1–2) via
   `Lean.collectAxioms` against `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`.
4. **Tier 3 — Fail-closed compiler-override & `unsafe` source guard:**
   scans `Permutahedra132213.lean` and all 22 `.lean` files in `Permutahedra132213/` (23 total)
   after stripping comments (nested block and line), string literals, raw strings, guillemets,
   and char literals, failing closed if any `unsafe`, `implemented_by`, `csimp`, or attribute
   `implemented_by`/`extern`/`csimp` appears.
-/

section StatementLocks

example : Permutahedra132213.PermutahedraMasterStatement :=
  Permutahedra132213.permutahedra_master_proved

example : Permutahedra132213.MainTheorem1Statement :=
  Permutahedra132213.mainTheorem1_proved

example : Permutahedra132213.MainTheorem2Statement :=
  Permutahedra132213.mainTheorem2_proved

example : Permutahedra132213.MainTheorem3Statement :=
  Permutahedra132213.mainTheorem3_proved

example : Permutahedra132213.MainTheorem4Statement :=
  Permutahedra132213.mainTheorem4_proved

example : Permutahedra132213.NonVacuityStatement :=
  Permutahedra132213.nonVacuity_proved

-- Explicit ∀ unfolding lock for Conjecture 26 (real & complex negative zeros, d >= 3)
example :
    (∀ d : ℕ, 3 ≤ d → Permutahedra132213.HasAllRealNegativeZeros (Permutahedra132213.HPoly d)) ∧
    (∀ d : ℕ, 3 ≤ d → ∀ w : ℂ, Polynomial.aeval w (Permutahedra132213.HPoly d) = 0 →
      w.im = 0 ∧ w.re < 0) :=
  ⟨Permutahedra132213.mainTheorem1_proved.1, Permutahedra132213.mainTheorem1_proved.2.1⟩

-- Explicit unfolding lock for the Section 10 single-repair threshold at d = 1215
example :
    (∀ d : ℕ, 4 ≤ d → d ≤ 1214 → 0 < Permutahedra132213.a_coeff d 3) ∧
    Permutahedra132213.a_coeff 1215 3 < 0 ∧
    (∀ d : ℕ, 1215 ≤ d → Permutahedra132213.a_coeff d 3 < 0) :=
  ⟨Permutahedra132213.mainTheorem2_proved.2.1,
   Permutahedra132213.mainTheorem2_proved.2.2.1,
   Permutahedra132213.mainTheorem2_proved.2.2.2.1⟩

end StatementLocks

namespace AuditHelpers

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- Extract all maximal identifier tokens (including guillemet-escaped identifiers) from stripped Lean source. -/
def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

/-- Return every `@[...]` and `attribute [...]` bracket body found in stripped Lean source,
    handling arbitrary whitespace and nested `[...]` brackets. -/
def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

/-- Resolve either a public declaration or a uniquely matching `private` declaration by user name. -/
def resolveByUserName (env : Lean.Environment) (target : Lean.Name) : Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then
      .ok hits[0]!
    else if hits.isEmpty then
      .error s!"missing declaration: {target}"
    else
      .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Zero-axiom certificate data records (strictly [])
  let z2CertRecords : List Name := [
    `Permutahedra132213.ZoneTwo.z2Cert1,
    `Permutahedra132213.ZoneTwo.z2Cert2,
    `Permutahedra132213.ZoneTwo.z2Cert3,
    `Permutahedra132213.ZoneTwo.z2Cert4,
    `Permutahedra132213.ZoneTwo.z2Cert5,
    `Permutahedra132213.ZoneTwo.z2Cert6,
    `Permutahedra132213.ZoneTwo.z2Cert7,
    `Permutahedra132213.ZoneTwo.z2Cert8
  ]
  IO.println "=== Tier 0: Z2Cert Data Records (strictly [], zero axioms, computable, safe) ==="
  for userNm in z2CertRecords do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 0] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      if isNoncomp then violations := violations.push s!"[Tier 0] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 0] {userNm} is unsafe"
      if !axioms.isEmpty then
        violations := violations.push s!"[Tier 0] {userNm} has non-empty axioms: {axioms.toList}"
      if !isNoncomp && !isUns && axioms.isEmpty then
        IO.println s!"  [OK-ZERO] {userNm} : [] (computable=true, unsafe=false)"

  -- Tier 1: Strictly propext-only computable certifiers & pure rfl witnesses (zero Classical.choice, zero Quot.sound)
  let allowedTier1 : List Name := [``propext]
  let tier1Targets : List (Name × Bool) := [
    (`Permutahedra132213.FiniteCert.runSWAR, true),
    (`Permutahedra132213.FiniteCert.cert_swar_d15, false),
    (`Permutahedra132213.FiniteCert.cert_swar_d229, false),
    (`Permutahedra132213.SingleRepairDisproof.checkA1A3Cert, true),
    (`Permutahedra132213.SingleRepairDisproof.checkA1A3Cert_true, false),
    (`Permutahedra132213.SingleRepairDisproof.checkPhiCert, true),
    (`Permutahedra132213.SingleRepairDisproof.checkPhiCert_true, false),
    (`Permutahedra132213.ZoneTwo.dyPowFast, true)
  ]
  IO.println "=== Tier 1: Core Pure-Nat Certifiers & rfl Witnesses (strictly [propext], zero choice/quot) ==="
  for (userNm, checkComp) in tier1Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := if checkComp then Lean.isNoncomputable env declName else false
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedTier1.contains ax
      if isNoncomp then
        violations := violations.push s!"[Tier 1] {userNm} is marked noncomputable"
      if isUns then
        violations := violations.push s!"[Tier 1] {userNm} is marked unsafe"
      if !disallowed.isEmpty then
        violations := violations.push
          s!"[Tier 1] {userNm} uses axiom(s) outside [propext]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        let tag := if checkComp then "computable=true" else "thm-rfl"
        IO.println s!"  [OK-T1] {userNm} : {axioms.toList} ({tag}, unsafe=false)"

  -- Tier 2: Standard 3 axioms ({propext, Classical.choice, Quot.sound}) — includes checkZ2Cert & master theorems
  let allowedTier2 : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier2Targets : List Name := [
    -- Master.lean (6 headline bundled theorems)
    `Permutahedra132213.permutahedra_master_proved,
    `Permutahedra132213.mainTheorem1_proved,
    `Permutahedra132213.mainTheorem2_proved,
    `Permutahedra132213.mainTheorem3_proved,
    `Permutahedra132213.mainTheorem4_proved,
    `Permutahedra132213.nonVacuity_proved,
    -- FiniteCert / Sound / Main / CDQ
    `Permutahedra132213.FiniteCert.FPoly_ode,
    `Permutahedra132213.FiniteCert.Atilde_ode,
    `Permutahedra132213.FiniteCert.powPlusGo_spec,
    `Permutahedra132213.FiniteCert.split_slot1_sound,
    `Permutahedra132213.FiniteCert.swarLeaf_spec,
    `Permutahedra132213.FiniteCert.runSWAR_sound,
    `Permutahedra132213.FiniteCert.finite_cert_d4_to_229,
    -- GeometryBridge / ASVMBridge / RepairCone
    `Permutahedra132213.GeometryBridge.av132213_card,
    `Permutahedra132213.GeometryBridge.theorem8_lattice_equiv,
    `Permutahedra132213.GeometryBridge.lemma12_connected_cycle_index,
    `Permutahedra132213.ASVMBridge.asvm_ehrhart_poly,
    `Permutahedra132213.ASVMBridge.small_lattice_counts,
    `Permutahedra132213.RepairCone.refined_worpitzky,
    `Permutahedra132213.RepairCone.asvm_ehrhart_wrapper,
    `Permutahedra132213.RepairCone.not_in_finiteRepairFamily_of_neg,
    `Permutahedra132213.RepairCone.corollary16_cone_decomp,
    `Permutahedra132213.RepairCone.lemma15_repair_compatible,
    `Permutahedra132213.RepairCone.lemma15_cStar_sharp,
    `Permutahedra132213.RepairCone.tail_pos_implies_simple_interlacing,
    `Permutahedra132213.RepairCone.simple_neg_implies_strictly_ULC,
    -- BookBase / LowerTailAndBook / ZoneOne
    `Permutahedra132213.LowerTailAndBook.RPoly_ode,
    `Permutahedra132213.LowerTailAndBook.PKernel_conv_dominance,
    `Permutahedra132213.LowerTailAndBook.rigorous_ch_bound,
    `Permutahedra132213.LowerTailAndBook.lower_tail_pos_d_ge_60,
    `Permutahedra132213.LowerTailAndBook.zone1_pos_d_ge_165,
    `Permutahedra132213.LowerTailAndBook.a_coeff_top_pos,
    -- SingleRepairBase / Tails / Disproof
    `Permutahedra132213.SingleRepairDisproof.C_coeff_asymp_bound,
    `Permutahedra132213.SingleRepairDisproof.a_coeff_asymptotic,
    `Permutahedra132213.SingleRepairDisproof.a_coeff_odd_eventually_neg,
    `Permutahedra132213.SingleRepairDisproof.finite_repair_family_insufficient,
    `Permutahedra132213.SingleRepairDisproof.a_coeff_one_neg_ge_305,
    `Permutahedra132213.SingleRepairDisproof.a_coeff_three_neg_ge_1820,
    `Permutahedra132213.SingleRepairDisproof.a_coeff_small_j1,
    `Permutahedra132213.SingleRepairDisproof.a_coeff_7_1_eq,
    `Permutahedra132213.SingleRepairDisproof.mainTheorem2_proved,
    -- ZoneTwoBase / Bounds / Engine / Sound / ZoneTwo (incl. checkZ2Cert & z2Cert1_ok..8_ok)
    `Permutahedra132213.ZoneTwo.sum_pkProb_ge_muInf,
    `Permutahedra132213.ZoneTwo.var_pkProb_sandwich,
    `Permutahedra132213.ZoneTwo.split_cf_peak_upper,
    `Permutahedra132213.ZoneTwo.pk_peak_lower_of_vmax,
    `Permutahedra132213.ZoneTwo.darroch_x_le_31_2,
    `Permutahedra132213.ZoneTwo.checkZ2Cert,
    `Permutahedra132213.ZoneTwo.zone2_interval_sound,
    `Permutahedra132213.ZoneTwo.z2Cert1_ok,
    `Permutahedra132213.ZoneTwo.z2Cert2_ok,
    `Permutahedra132213.ZoneTwo.z2Cert3_ok,
    `Permutahedra132213.ZoneTwo.z2Cert4_ok,
    `Permutahedra132213.ZoneTwo.z2Cert5_ok,
    `Permutahedra132213.ZoneTwo.z2Cert6_ok,
    `Permutahedra132213.ZoneTwo.z2Cert7_ok,
    `Permutahedra132213.ZoneTwo.z2Cert8_ok,
    `Permutahedra132213.ZoneTwo.zone2_upper_pos_d_ge_230
  ]
  IO.println "=== Tier 2: checkZ2Cert & Principal Theorems ({propext, Classical.choice, Quot.sound}, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedTier2.contains ax
      if isUns then
        violations := violations.push s!"[Tier 2] {userNm} is marked unsafe"
      if !disallowed.isEmpty then
        violations := violations.push
          s!"[Tier 2] {userNm} uses disallowed axiom(s): {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override & unsafe source guard across all 23 exported .lean files
  IO.println "=== Tier 3: Exported .lean Compiler-Override & Unsafe Source Guard ==="
  let pkgDir : System.FilePath := "Permutahedra132213"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["Permutahedra132213.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 23 then
    violations := violations.push
      s!"[Tier 3] expected exactly 23 exported .lean files (22 modules + thin barrel), found {leanFiles.size}"
  let forbiddenIdents : List String := ["unsafe", "implemented_by", "csimp"]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe / implemented_by / extern / csimp)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED DUAL-TIER AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 ({z2CertRecords.length} zero-axiom records), Tier 1 ({tier1Targets.length} propext-only targets), Tier 2 ({tier2Targets.length} standard-axiom declarations incl. checkZ2Cert & master theorems), Tier 3 ({leanFiles.size} exported .lean files clean)."
